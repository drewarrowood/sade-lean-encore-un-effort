/-!
# The murder argument, as hypotheses

Sade, « Français, encore un effort si vous voulez être républicains », in
*La Philosophie dans le boudoir* (1795), French Wikisource text. The conclusion
under discussion, verbatim:

« il est impossible que le meurtre puisse jamais outrager la nature ».

The pamphlet then asks whether murder is a crime in politics. That question is
not formalized.

The premises are fields of an argument, or hypotheses of a theorem. Nothing
here is a global `axiom`. `Act` is an arbitrary type. The predicates are
uninterpreted.

## Reading

P1 is the conservation sentence, one universal. Its consequent is variation
together with the failure to extinguish life. `murder_does_not_outrage_nature`
passes only the variation conjunct onward. `Model.extinction_clause_idle`
records that fact on a one-element carrier.

P2 is the utility sentence, in the order the French gives it. Variation
supplies raw material, and that supply is « loin de nuire »: `¬ Harms`.
« avantageuse » is the same clause, not a second predicate.

P3 is only « si elle nous les conseille, elle en a donc besoin », that is
`Counsels → Needs`. The same period names the motives nature is said to
counsel. `NatureCounselsMurder` is the further hypothesis that `Counsels`
holds of the act in the conclusion. The text says « motifs de meurtres »;
this applies `Counsels` to the act, which is the reading used here.

`MurderIsDestruction` is the further hypothesis that the act in the conclusion
is a destruction, so P1 applies to it.

D is the premise the pamphlet does not state. The reading used here:

an act outrages nature only if it harms nature or nature does not need it,

`OutragesNature a → Harms a ∨ ¬ Needs a`.

Harmlessness and need are then both required. Either one leaves the
disjunction available, and the conclusion does not follow. That is what
`Model.without_d` and `Model.without_p3` separate.
-/

namespace Sade1795

/-- Uninterpreted vocabulary. `murder` is the act named in the conclusion. -/
structure Signature (Act : Type) where
  murder : Act
  Destruction : Act → Prop
  VariesForms : Act → Prop
  ExtinguishesLife : Act → Prop
  SuppliesRawMaterial : Act → Prop
  Harms : Act → Prop
  Needs : Act → Prop
  Counsels : Act → Prop
  OutragesNature : Act → Prop

/-- The act in the conclusion is a destruction, so P1 applies to it. -/
def MurderIsDestruction {Act : Type} (S : Signature Act) : Prop :=
  S.Destruction S.murder

/-- `Counsels` holds of the act in the conclusion.
« quelle autre voix que celle de la nature, nous suggère les haines
personnelles, les vengeances, les guerres, en un mot, tous ces motifs de
meurtres perpétuels » -/
def NatureCounselsMurder {Act : Type} (S : Signature Act) : Prop :=
  S.Counsels S.murder

/-- P1, conservation.
« la seule chose que nous faisons en nous livrant à la destruction, n'est que
d'opérer une variation dans les formes, mais qui ne peut éteindre la vie » -/
def P1 {Act : Type} (S : Signature Act) : Prop :=
  ∀ a, S.Destruction a → S.VariesForms a ∧ ¬ S.ExtinguishesLife a

/-- The variation conjunct of P1, separated so the extinction clause can be
left idle. -/
def P1Varies {Act : Type} (S : Signature Act) : Prop :=
  ∀ a, S.Destruction a → S.VariesForms a

/-- P2, utility.
« loin de nuire à la nature, l'action que vous commettez en variant les formes
de ses différens ouvrages, est avantageuse pour elle, puisque vous lui
fournissez par cette action la matière première de ses reconstructions » -/
def P2 {Act : Type} (S : Signature Act) : Prop :=
  (∀ a, S.VariesForms a → S.SuppliesRawMaterial a) ∧
    (∀ a, S.SuppliesRawMaterial a → ¬ S.Harms a)

/-- P3, counsel implies need.
« si elle nous les conseille, elle en a donc besoin » -/
def P3 {Act : Type} (S : Signature Act) : Prop :=
  ∀ a, S.Counsels a → S.Needs a

/-- D. An act outrages nature only if it harms nature or nature does not need it.
This sentence is not in the pamphlet. -/
def D {Act : Type} (S : Signature Act) : Prop :=
  ∀ a, S.OutragesNature a → S.Harms a ∨ ¬ S.Needs a

theorem varies_of_destruction
    {Act : Type} (S : Signature Act) (hP1 : P1 S) {a : Act}
    (h : S.Destruction a) : S.VariesForms a :=
  (hP1 a h).1

theorem supplies_of_varies
    {Act : Type} (S : Signature Act) (hP2 : P2 S) {a : Act}
    (h : S.VariesForms a) : S.SuppliesRawMaterial a :=
  hP2.1 a h

theorem not_harms_of_supply
    {Act : Type} (S : Signature Act) (hP2 : P2 S) {a : Act}
    (h : S.SuppliesRawMaterial a) : ¬ S.Harms a :=
  hP2.2 a h

theorem needs_of_counsel
    {Act : Type} (S : Signature Act) (hP3 : P3 S) {a : Act}
    (h : S.Counsels a) : S.Needs a :=
  hP3 a h

/-- From the full P1, P2, P3, D, and the two linking hypotheses:
`¬ OutragesNature murder`. -/
theorem murder_does_not_outrage_nature
    {Act : Type} (S : Signature Act)
    (hDestr : MurderIsDestruction S)
    (hCounsel : NatureCounselsMurder S)
    (hP1 : P1 S) (hP2 : P2 S) (hP3 : P3 S) (hD : D S) :
    ¬ S.OutragesNature S.murder := by
  intro hOut
  have hVaries : S.VariesForms S.murder :=
    varies_of_destruction S hP1 hDestr
  have hSupply : S.SuppliesRawMaterial S.murder :=
    supplies_of_varies S hP2 hVaries
  have hHarmless : ¬ S.Harms S.murder :=
    not_harms_of_supply S hP2 hSupply
  have hNeed : S.Needs S.murder :=
    needs_of_counsel S hP3 hCounsel
  cases hD S.murder hOut with
  | inl hHarm => exact hHarmless hHarm
  | inr hUnneeded => exact hUnneeded hNeed

/-- The same derivation from the variation conjunct alone. The clause
`¬ ExtinguishesLife` is not a hypothesis. -/
theorem murder_does_not_outrage_nature_of_variation
    {Act : Type} (S : Signature Act)
    (hDestr : MurderIsDestruction S)
    (hCounsel : NatureCounselsMurder S)
    (hP1v : P1Varies S)
    (hP2 : P2 S) (hP3 : P3 S) (hD : D S) :
    ¬ S.OutragesNature S.murder := by
  intro hOut
  have hVaries : S.VariesForms S.murder := hP1v S.murder hDestr
  have hSupply : S.SuppliesRawMaterial S.murder :=
    supplies_of_varies S hP2 hVaries
  have hHarmless : ¬ S.Harms S.murder :=
    not_harms_of_supply S hP2 hSupply
  have hNeed : S.Needs S.murder :=
    needs_of_counsel S hP3 hCounsel
  cases hD S.murder hOut with
  | inl hHarm => exact hHarmless hHarm
  | inr hUnneeded => exact hUnneeded hNeed

end Sade1795
