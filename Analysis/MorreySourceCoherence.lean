module

public import MorreySourceEvaluation
public import PDE.Spaces.Sobolev.Inequalities.Morrey.HigherOrder.ClassicalBoundary
public import PDE.FDeriv.PartialDeriv
public import SourceClosureJets

/-! Genuine derivative fields from two Sobolev/Morrey reconstructions agree
on the entire physical closure whenever their scalar bases agree a.e.
The proof uses true local derivative equality, the actual classical
identification of the Morrey fields and continuous closure uniqueness.
No agreement of derivative traces or derivative coordinates is an input.
Reuse: pinned Apache-2.0 PDEAtlas classical Morrey reconstruction,
Mathlib genuine germ locality and AE uniqueness, and the separately
root-authoredCodex AI-reviewed SourceClosureJets closure-uniqueness lemma.
New assembly: Codex AI. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.SobolevLift

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace Filter
open scoped ENNReal Sobolev Topology

theorem eqOn_iteratedPartialDeriv_of_isOpen
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (he : EqOn f g Ω)
    (β : List (Fin n)) :
    EqOn (PDE.iteratedPartialDeriv β f) (PDE.iteratedPartialDeriv β g) Ω := by
  induction β with
  | nil => exact he
  | cons i β ih =>
    intro x hx
    have heq : Filter.EventuallyEq (nhds x)
        (PDE.iteratedPartialDeriv β f) (PDE.iteratedPartialDeriv β g) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact ih hy
    change PDE.partialDeriv i (PDE.iteratedPartialDeriv β f) x =
      PDE.partialDeriv i (PDE.iteratedPartialDeriv β g) x
    unfold PDE.partialDeriv
    rw [heq.fderiv_eq]

theorem finiteMorreyDerivativeRepresentativeOn_eqOn_closure_of_base_ae
    {m r s : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    {p q p' q' : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal p')] [Boundary.C1ExtensionAtlas (m+1) Ω]
    (hΩ : IsOpen Ω)
    (hp : ((m+1 : ℕ) : ℝ) < p) (hpq : p.HolderConjugate q)
    (hp' : ((m+1 : ℕ) : ℝ) < p') (hpq' : p'.HolderConjugate q')
    (U : W^{r,ENNReal.ofReal p}(Ω)) (V : W^{s,ENNReal.ofReal p'}(Ω))
    (hbase : baseRepresentative U =ᵐ[domainMeasure (m+1) Ω] baseRepresentative V)
    (α : List (Fin (m+1))) (hαU : α.length + 1 ≤ r) (hαV : α.length + 1 ≤ s) :
    EqOn (finiteMorreyDerivativeRepresentativeOn hp hpq α hαU U)
      (finiteMorreyDerivativeRepresentativeOn hp' hpq' α hαV V) (closure Ω) := by
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  have hU0 := morreySourceBase_ae hp hpq (by omega : 1 ≤ r)
    (ContinuousLinearMap.id ℝ (W^{r,ENNReal.ofReal p}(Ω))) U
  have hV0 := morreySourceBase_ae hp' hpq' (by omega : 1 ≤ s)
    (ContinuousLinearMap.id ℝ (W^{s,ENNReal.ofReal p'}(Ω))) V
  change finiteMorreyDerivativeRepresentativeOn hp hpq [] (by simp only [List.length_nil, Nat.zero_add]; omega) U
    =ᵐ[domainMeasure (m+1) Ω] baseRepresentative U at hU0
  change finiteMorreyDerivativeRepresentativeOn hp' hpq' [] (by simp only [List.length_nil, Nat.zero_add]; omega) V
    =ᵐ[domainMeasure (m+1) Ω] baseRepresentative V at hV0
  have he0 : EqOn (finiteMorreyDerivativeRepresentativeOn hp hpq [] (by simp only [List.length_nil, Nat.zero_add]; omega) U)
      (finiteMorreyDerivativeRepresentativeOn hp' hpq' [] (by simp only [List.length_nil, Nat.zero_add]; omega) V) Ω :=
    Measure.eqOn_open_of_ae_eq (hU0.trans (hbase.trans hV0.symm)) hΩ
      (continuous_finiteMorreyDerivativeRepresentativeOn hp hpq [] (by simp only [List.length_nil, Nat.zero_add]; omega) U).continuousOn
      (continuous_finiteMorreyDerivativeRepresentativeOn hp' hpq' [] (by simp only [List.length_nil, Nat.zero_add]; omega) V).continuousOn
  have hd := eqOn_iteratedPartialDeriv_of_isOpen hΩ he0 α.reverse
  have heα : EqOn (finiteMorreyDerivativeRepresentativeOn hp hpq α hαU U)
      (finiteMorreyDerivativeRepresentativeOn hp' hpq' α hαV V) Ω := by
    intro x hx
    have hu := iteratedPartialDeriv_finiteMorreyDerivativeRepresentativeOn
      hp hpq [] α.reverse (by simpa using hαU) U hx
    have hv := iteratedPartialDeriv_finiteMorreyDerivativeRepresentativeOn
      hp' hpq' [] α.reverse (by simpa using hαV) V hx
    have hu' : PDE.iteratedPartialDeriv α.reverse
        (finiteMorreyDerivativeRepresentativeOn hp hpq [] (by simp only [List.length_nil, Nat.zero_add]; omega) U) x =
        finiteMorreyDerivativeRepresentativeOn hp hpq α hαU U x := by
      simpa only [List.reverse_reverse,List.nil_append] using hu
    have hv' : PDE.iteratedPartialDeriv α.reverse
        (finiteMorreyDerivativeRepresentativeOn hp' hpq' [] (by simp only [List.length_nil, Nat.zero_add]; omega) V) x =
        finiteMorreyDerivativeRepresentativeOn hp' hpq' α hαV V x := by
      simpa only [List.reverse_reverse,List.nil_append] using hv
    exact hu'.symm.trans ((hd hx).trans hv')
  intro x hx
  exact GreenSource.eq_at_closure_of_continuousAt_eqOn hx
    (continuous_finiteMorreyDerivativeRepresentativeOn hp hpq α hαU U).continuousAt
    (continuous_finiteMorreyDerivativeRepresentativeOn hp' hpq' α hαV V).continuousAt heα

end WeightedCalderon.SobolevLift
end
