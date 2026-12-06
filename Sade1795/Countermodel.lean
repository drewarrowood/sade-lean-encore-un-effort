import Sade1795.Signature

/-!
# One-element countermodels

`Act` has a single constructor, `murder`. Every predicate is a Boolean at that
point. A universal premise holds when it holds at that point.

`without_d` and `without_p3` are the load-bearing pair: every other premise
holds, and `OutragesNature murder` is true. The same shape is given for P1,
P2, and the two linking hypotheses.

Where a premise holds because its antecedent is false, the theorem's
docstring says so.
-/

namespace Sade1795.Model

open Sade1795

inductive Act where
  | murder

/-- The carrier is the one constructor `murder`. -/
theorem act_unique (a : Act) : a = Act.murder := by
  cases a
  rfl

structure Bits where
  destruction : Bool
  varies : Bool
  extinguishes : Bool
  supplies : Bool
  harms : Bool
  counsels : Bool
  needs : Bool
  outrages : Bool

def sig (b : Bits) : Signature Act where
  murder := .murder
  Destruction := fun _ => b.destruction = true
  VariesForms := fun _ => b.varies = true
  ExtinguishesLife := fun _ => b.extinguishes = true
  SuppliesRawMaterial := fun _ => b.supplies = true
  Harms := fun _ => b.harms = true
  Needs := fun _ => b.needs = true
  Counsels := fun _ => b.counsels = true
  OutragesNature := fun _ => b.outrages = true

theorem eq_false_ne_true {b : Bool} (h : b = false) : ¬ b = true := by
  intro ht
  cases b with
  | false => nomatch ht
  | true => nomatch h

theorem exfalso_eq {p : Prop} {b : Bool} (hf : b = false) (ht : b = true) : p :=
  False.elim (eq_false_ne_true hf ht)

theorem destr_of (b : Bits) (h : b.destruction = true) : MurderIsDestruction (sig b) := h

theorem not_destr_of (b : Bits) (h : b.destruction = false) : ¬ MurderIsDestruction (sig b) :=
  eq_false_ne_true h

theorem counsel_of (b : Bits) (h : b.counsels = true) : NatureCounselsMurder (sig b) := h

theorem not_counsel_of (b : Bits) (h : b.counsels = false) : ¬ NatureCounselsMurder (sig b) :=
  eq_false_ne_true h

theorem outrage_of (b : Bits) (h : b.outrages = true) :
    (sig b).OutragesNature (sig b).murder := h

theorem not_outrage_of (b : Bits) (h : b.outrages = false) :
    ¬ (sig b).OutragesNature (sig b).murder :=
  eq_false_ne_true h

theorem p1_of (b : Bits)
    (hv : b.destruction = true → b.varies = true)
    (he : b.destruction = true → b.extinguishes = false) :
    P1 (sig b) := by
  intro a hDestr
  cases a
  refine ⟨hv hDestr, ?_⟩
  intro hExt
  exact eq_false_ne_true (he hDestr) hExt

theorem p1varies_of (b : Bits)
    (hv : b.destruction = true → b.varies = true) :
    P1Varies (sig b) := by
  intro a hDestr
  cases a
  exact hv hDestr

theorem p2_of (b : Bits)
    (hs : b.varies = true → b.supplies = true)
    (hh : b.supplies = true → b.harms = false) :
    P2 (sig b) := by
  constructor
  · intro a hv
    cases a
    exact hs hv
  · intro a hSup hHarm
    cases a
    exact eq_false_ne_true (hh hSup) hHarm

theorem p3_of (b : Bits) (hn : b.counsels = true → b.needs = true) : P3 (sig b) := by
  intro a hC
  cases a
  exact hn hC

theorem d_of_not_outrage (b : Bits) (ho : b.outrages = false) : D (sig b) := by
  intro a hOut
  cases a
  exact False.elim (eq_false_ne_true ho hOut)

theorem d_of_harms (b : Bits) (hh : b.harms = true) : D (sig b) := by
  intro a _hOut
  cases a
  exact Or.inl hh

theorem d_of_not_needs (b : Bits) (hn : b.needs = false) : D (sig b) := by
  intro a _hOut
  cases a
  exact Or.inr (eq_false_ne_true hn)

theorem not_d_of (b : Bits) (ho : b.outrages = true) (hh : b.harms = false)
    (hn : b.needs = true) : ¬ D (sig b) := by
  intro hD
  cases hD .murder ho with
  | inl hHarm => exact eq_false_ne_true hh hHarm
  | inr hNotNeed => exact hNotNeed hn

theorem not_p1_of_varies (b : Bits) (hd : b.destruction = true) (hv : b.varies = false) :
    ¬ P1 (sig b) := by
  intro hP1
  exact eq_false_ne_true hv (hP1 .murder hd).1

theorem not_p1_of_extinction (b : Bits) (hd : b.destruction = true)
    (he : b.extinguishes = true) : ¬ P1 (sig b) := by
  intro hP1
  exact (hP1 .murder hd).2 he

theorem not_p2_benefit (b : Bits) (hs : b.supplies = true) (hh : b.harms = true) :
    ¬ P2 (sig b) := by
  intro hP2
  exact hP2.2 .murder hs hh

theorem not_p3_of (b : Bits) (hc : b.counsels = true) (hn : b.needs = false) :
    ¬ P3 (sig b) := by
  intro hP3
  exact eq_false_ne_true hn (hP3 .murder hc)

/-- Every premise holds, and the conclusion holds with them.
`outrages = false`, so D's antecedent is false at the only act. -/
def satBits : Bits where
  destruction := true
  varies := true
  extinguishes := false
  supplies := true
  harms := false
  counsels := true
  needs := true
  outrages := false

theorem premises_satisfiable :
    MurderIsDestruction (sig satBits) ∧
      NatureCounselsMurder (sig satBits) ∧
        P1 (sig satBits) ∧
          P2 (sig satBits) ∧
            P3 (sig satBits) ∧
              D (sig satBits) ∧
                ¬ (sig satBits).OutragesNature (sig satBits).murder :=
  ⟨destr_of satBits rfl, counsel_of satBits rfl,
    p1_of satBits (fun _ => rfl) (fun _ => rfl),
    p2_of satBits (fun _ => rfl) (fun _ => rfl),
    p3_of satBits (fun _ => rfl),
    d_of_not_outrage satBits rfl,
    not_outrage_of satBits rfl⟩

/-- The general derivation applies to `satBits`. -/
theorem sat_conclusion_by_derivation :
    ¬ (sig satBits).OutragesNature (sig satBits).murder :=
  murder_does_not_outrage_nature (sig satBits)
    (destr_of satBits rfl) (counsel_of satBits rfl)
    (p1_of satBits (fun _ => rfl) (fun _ => rfl))
    (p2_of satBits (fun _ => rfl) (fun _ => rfl))
    (p3_of satBits (fun _ => rfl))
    (d_of_not_outrage satBits rfl)

/-! ## D dropped

Harmless, needed, counseled, a variation that supplies raw material.
`OutragesNature murder` is true, so D fails and the conclusion fails. -/

def dropD : Bits where
  destruction := true
  varies := true
  extinguishes := false
  supplies := true
  harms := false
  counsels := true
  needs := true
  outrages := true

theorem without_d :
    MurderIsDestruction (sig dropD) ∧
      NatureCounselsMurder (sig dropD) ∧
        P1 (sig dropD) ∧
          P2 (sig dropD) ∧
            P3 (sig dropD) ∧
              ¬ D (sig dropD) ∧
                (sig dropD).OutragesNature (sig dropD).murder :=
  ⟨destr_of dropD rfl, counsel_of dropD rfl,
    p1_of dropD (fun _ => rfl) (fun _ => rfl),
    p2_of dropD (fun _ => rfl) (fun _ => rfl),
    p3_of dropD (fun _ => rfl),
    not_d_of dropD rfl rfl rfl,
    outrage_of dropD rfl⟩

/-! ## P3 dropped

Nature counsels the act and does not need it. The act does not harm.
D holds because the need fails. The conclusion fails. -/

def dropP3 : Bits where
  destruction := true
  varies := true
  extinguishes := false
  supplies := true
  harms := false
  counsels := true
  needs := false
  outrages := true

theorem without_p3 :
    MurderIsDestruction (sig dropP3) ∧
      NatureCounselsMurder (sig dropP3) ∧
        P1 (sig dropP3) ∧
          P2 (sig dropP3) ∧
            ¬ P3 (sig dropP3) ∧
              D (sig dropP3) ∧
                (sig dropP3).OutragesNature (sig dropP3).murder :=
  ⟨destr_of dropP3 rfl, counsel_of dropP3 rfl,
    p1_of dropP3 (fun _ => rfl) (fun _ => rfl),
    p2_of dropP3 (fun _ => rfl) (fun _ => rfl),
    not_p3_of dropP3 rfl rfl,
    d_of_not_needs dropP3 rfl,
    outrage_of dropP3 rfl⟩

/-! ## P1 dropped

The act is a destruction, does not vary forms, and does not extinguish life.
P1 fails on the variation conjunct. The act harms, so D holds. P2 holds
because `VariesForms` is false. The conclusion fails. -/

def dropP1 : Bits where
  destruction := true
  varies := false
  extinguishes := false
  supplies := false
  harms := true
  counsels := true
  needs := true
  outrages := true

theorem without_p1 :
    MurderIsDestruction (sig dropP1) ∧
      NatureCounselsMurder (sig dropP1) ∧
        ¬ P1 (sig dropP1) ∧
          P2 (sig dropP1) ∧
            P3 (sig dropP1) ∧
              D (sig dropP1) ∧
                (sig dropP1).OutragesNature (sig dropP1).murder :=
  ⟨destr_of dropP1 rfl, counsel_of dropP1 rfl,
    not_p1_of_varies dropP1 rfl rfl,
    p2_of dropP1
      (fun h => exfalso_eq (rfl : dropP1.varies = false) h)
      (fun h => exfalso_eq (rfl : dropP1.supplies = false) h),
    p3_of dropP1 (fun _ => rfl),
    d_of_harms dropP1 rfl,
    outrage_of dropP1 rfl⟩

/-! ## P2 dropped

The act varies forms and supplies raw material, and it harms.
The supply conjunct holds; `P2` fails on `¬ Harms`. D holds because the act
harms. The conclusion fails. -/

def dropP2 : Bits where
  destruction := true
  varies := true
  extinguishes := false
  supplies := true
  harms := true
  counsels := true
  needs := true
  outrages := true

theorem without_p2 :
    MurderIsDestruction (sig dropP2) ∧
      NatureCounselsMurder (sig dropP2) ∧
        P1 (sig dropP2) ∧
          ¬ P2 (sig dropP2) ∧
            P3 (sig dropP2) ∧
              D (sig dropP2) ∧
                (sig dropP2).OutragesNature (sig dropP2).murder :=
  ⟨destr_of dropP2 rfl, counsel_of dropP2 rfl,
    p1_of dropP2 (fun _ => rfl) (fun _ => rfl),
    not_p2_benefit dropP2 rfl rfl,
    p3_of dropP2 (fun _ => rfl),
    d_of_harms dropP2 rfl,
    outrage_of dropP2 rfl⟩

/-! ## `MurderIsDestruction` dropped

`Destruction`, `VariesForms`, and `SuppliesRawMaterial` are false, so P1 and
P2 hold by false antecedents. The act harms and outrages nature. D and P3
hold. The conclusion fails. -/

def dropDestr : Bits where
  destruction := false
  varies := false
  extinguishes := false
  supplies := false
  harms := true
  counsels := true
  needs := true
  outrages := true

theorem without_murder_is_destruction :
    ¬ MurderIsDestruction (sig dropDestr) ∧
      NatureCounselsMurder (sig dropDestr) ∧
        P1 (sig dropDestr) ∧
          P2 (sig dropDestr) ∧
            P3 (sig dropDestr) ∧
              D (sig dropDestr) ∧
                (sig dropDestr).OutragesNature (sig dropDestr).murder :=
  ⟨not_destr_of dropDestr rfl, counsel_of dropDestr rfl,
    p1_of dropDestr
      (fun h => exfalso_eq (rfl : dropDestr.destruction = false) h)
      (fun h => exfalso_eq (rfl : dropDestr.destruction = false) h),
    p2_of dropDestr
      (fun h => exfalso_eq (rfl : dropDestr.varies = false) h)
      (fun h => exfalso_eq (rfl : dropDestr.supplies = false) h),
    p3_of dropDestr (fun _ => rfl),
    d_of_harms dropDestr rfl,
    outrage_of dropDestr rfl⟩

/-! ## `NatureCounselsMurder` dropped

The utility chain holds, and nature does not counsel the act, so P3 holds by
a false antecedent. Need fails, so D holds. The conclusion fails. -/

def dropCounsel : Bits where
  destruction := true
  varies := true
  extinguishes := false
  supplies := true
  harms := false
  counsels := false
  needs := false
  outrages := true

theorem without_nature_counsels_murder :
    MurderIsDestruction (sig dropCounsel) ∧
      ¬ NatureCounselsMurder (sig dropCounsel) ∧
        P1 (sig dropCounsel) ∧
          P2 (sig dropCounsel) ∧
            P3 (sig dropCounsel) ∧
              D (sig dropCounsel) ∧
                (sig dropCounsel).OutragesNature (sig dropCounsel).murder :=
  ⟨destr_of dropCounsel rfl, not_counsel_of dropCounsel rfl,
    p1_of dropCounsel (fun _ => rfl) (fun _ => rfl),
    p2_of dropCounsel (fun _ => rfl) (fun _ => rfl),
    p3_of dropCounsel (fun h => exfalso_eq (rfl : dropCounsel.counsels = false) h),
    d_of_not_needs dropCounsel rfl,
    outrage_of dropCounsel rfl⟩

/-! ## The extinction clause is idle

The act varies forms and extinguishes life, so full P1 fails, while
`P1Varies` holds. The other premises hold. The conclusion follows from the
variation derivation. -/

def extinguishesBits : Bits where
  destruction := true
  varies := true
  extinguishes := true
  supplies := true
  harms := false
  counsels := true
  needs := true
  outrages := false

theorem extinction_clause_idle :
    MurderIsDestruction (sig extinguishesBits) ∧
      NatureCounselsMurder (sig extinguishesBits) ∧
        P1Varies (sig extinguishesBits) ∧
          ¬ P1 (sig extinguishesBits) ∧
            P2 (sig extinguishesBits) ∧
              P3 (sig extinguishesBits) ∧
                D (sig extinguishesBits) ∧
                  ¬ (sig extinguishesBits).OutragesNature (sig extinguishesBits).murder := by
  have hDestr : MurderIsDestruction (sig extinguishesBits) := destr_of extinguishesBits rfl
  have hCounsel : NatureCounselsMurder (sig extinguishesBits) := counsel_of extinguishesBits rfl
  have hVaries : P1Varies (sig extinguishesBits) :=
    p1varies_of extinguishesBits (fun _ => rfl)
  have hP2 : P2 (sig extinguishesBits) :=
    p2_of extinguishesBits (fun _ => rfl) (fun _ => rfl)
  have hP3 : P3 (sig extinguishesBits) := p3_of extinguishesBits (fun _ => rfl)
  have hD : D (sig extinguishesBits) := d_of_not_outrage extinguishesBits rfl
  exact ⟨hDestr, hCounsel, hVaries,
    not_p1_of_extinction extinguishesBits rfl rfl,
    hP2, hP3, hD,
    murder_does_not_outrage_nature_of_variation (sig extinguishesBits)
      hDestr hCounsel hVaries hP2 hP3 hD⟩

end Sade1795.Model
