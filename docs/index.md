---
title: Encore un effort
---

# Encore un effort

« il est impossible que le meurtre puisse jamais outrager la nature. »

From the premises quoted below, murder does not outrage nature, and each of D and P3 has a one-element model in which the other premises hold and that conclusion fails.

Lean checks the steps, not whether the definitions or premises are true, nor whether the formalization matches Sade's text.

## Source

Sade, « Français, encore un effort si vous voulez être républicains », in *La Philosophie dans le boudoir* (1795), French Wikisource text. No page numbers.

**Conclusion.** « il est impossible que le meurtre puisse jamais outrager la nature ».

**P1, conservation.** « la seule chose que nous faisons en nous livrant à la destruction, n'est que d'opérer une variation dans les formes, mais qui ne peut éteindre la vie ».

`∀ a, Destruction a → VariesForms a ∧ ¬ ExtinguishesLife a`

**P2, utility.** « loin de nuire à la nature, l'action que vous commettez en variant les formes de ses différens ouvrages, est avantageuse pour elle, puisque vous lui fournissez par cette action la matière première de ses reconstructions ».

`∀ a, VariesForms a → SuppliesRawMaterial a` and `∀ a, SuppliesRawMaterial a → ¬ Harms a`. « loin de nuire » and « avantageuse » are `¬ Harms`.

**P3, counsel implies need.** « si elle nous les conseille, elle en a donc besoin ». The same period says what is counseled: « quelle autre voix que celle de la nature, nous suggère les haines personnelles, les vengeances, les guerres, en un mot, tous ces motifs de meurtres perpétuels ».

`∀ a, Counsels a → Needs a`. `NatureCounselsMurder` is the further hypothesis that `Counsels` holds of the act. The sentence says « motifs de meurtres »; the formalization puts `Counsels` on the act.

**D.** The pamphlet does not state this premise. The reading used here: an act outrages nature only if it harms nature or nature does not need it.

`∀ a, OutragesNature a → Harms a ∨ ¬ Needs a`

`MurderIsDestruction` is the further hypothesis that the act in the conclusion is a destruction, so P1 applies to it.

## Declarations

`murder_does_not_outrage_nature` is `¬ OutragesNature murder`.

`premises_satisfiable` is a one-element model of every premise. `sat_conclusion_by_derivation` runs the general proof on that model.

`without_d` and `without_p3` keep the other premises and make `OutragesNature murder` true. The same shape is `without_p1`, `without_p2`, `without_murder_is_destruction`, and `without_nature_counsels_murder`.

`extinction_clause_idle`: the act varies forms and extinguishes life, so full P1 fails, and `murder_does_not_outrage_nature_of_variation` still gives the conclusion.

`Sade1795.Model.Act` has one constructor, `murder`.

## Build

Toolchain `leanprover/lean4:v4.36.0`. Core Lean only. `lake build`.

`#print axioms` for each theorem above is in [AXIOMS.md](https://github.com/drewarrowood/sade-lean-encore-un-effort/blob/main/AXIOMS.md). None of them depends on an axiom. The commands are in `Sade1795/Axioms.lean`.

Part of the [house of Lean builds](https://drewarrowood.github.io/house-lean-builds/).
