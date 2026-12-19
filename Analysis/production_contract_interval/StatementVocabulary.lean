module
public import production_contract_full.StatementVocabulary
/-! Mathlib-only ordinary one-dimensional assertion, manuscript 213--215.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false

def intervalOpens (a b : ℝ) : TopologicalSpace.Opens (Space 1) :=
  ⟨{x | a<x 0 ∧ x 0 < b},by
    have h : Continuous (fun x : Space 1 => x 0) :=
      (PiLp.proj 2 (fun _ : Fin 1 => ℝ) (𝕜 := ℝ) 0).continuous
    exact isOpen_Ioo.preimage h⟩

def intervalPoint (t : ℝ) : Space 1 := WithLp.toLp 2 (fun _ : Fin 1 => t)

def intervalAffine (a b A B : ℝ) (x : Space 1) : ℝ :=
  A+((B-A)/(b-a))*(x 0-a)

def intervalResistance (p : ℝ) (gamma : Space 1 → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (gamma (intervalPoint t))^(-1/(p-1))

def intervalBoundaryFlux (p R A B : ℝ) : ℝ :=
  |(B-A)/R|^(p-2)*((B-A)/R)

def HasFullIntervalDNFormula (p a b : ℝ) (gamma : Space 1 → ℝ) : Prop :=
  (∀ (f : Space 1 → ℝ) (gf : Space 1 → Space 1),
    MemW1p (intervalOpens a b) p f gf →
      ∃ u : Space 1 → ℝ, ContDiff ℝ ∞ u ∧
        IsWeakSolution (intervalOpens a b) p gamma u (gradient u) ∧
        SameTrace (intervalOpens a b) p u f (gradient u) gf) ∧
  ∀ (A B C D : ℝ) (u : Space 1 → ℝ) (g : Space 1 → Space 1),
    IsWeakSolution (intervalOpens a b) p gamma u g →
    SameTrace (intervalOpens a b) p u (intervalAffine a b A B)
      g (gradient (intervalAffine a b A B)) →
    ∀ (H : Space 1 → ℝ) (hH : Space 1 → Space 1),
      MemW1p (intervalOpens a b) p H hH →
      SameTrace (intervalOpens a b) p H (intervalAffine a b C D)
        hH (gradient (intervalAffine a b C D)) →
      Integrable (fluxPairDensity p gamma g hH) (domainMeasure (intervalOpens a b)) ∧
      dnPairing (intervalOpens a b) p gamma g hH=
        intervalBoundaryFlux p (intervalResistance p gamma a b) A B*(D-C)

def OneDimensionalDNIntegralDependence : Prop :=
  (∀ (p : ℝ),1 < p → ∀ (a b : ℝ),a < b → ∀ (gamma : Space 1 → ℝ),
    SmoothPositiveWeight (intervalOpens a b) gamma →
      0 < intervalResistance p gamma a b ∧ HasFullIntervalDNFormula p a b gamma ∧
      ∀ gamma2 : Space 1 → ℝ,
        SmoothPositiveWeight (intervalOpens a b) gamma2 →
        intervalResistance p gamma a b=intervalResistance p gamma2 a b →
        SameNonlinearDN (intervalOpens a b) p gamma gamma2) ∧
  ∀ (p : ℝ),1 < p →
    ∃ gamma1 gamma2 : Space 1 → ℝ,
      ContDiff ℝ ∞ gamma1 ∧ ContDiff ℝ ∞ gamma2 ∧
      (∀ x,0 < gamma1 x ∧ 0 < gamma2 x) ∧
      (∀ x∈closure ((intervalOpens 0 1 : TopologicalSpace.Opens (Space 1)) : Set (Space 1)),
        1≤gamma1 x ∧ gamma1 x≤Real.exp 1 ∧
          1≤gamma2 x ∧ gamma2 x≤Real.exp 1) ∧
      gamma1 (intervalPoint (1/4))<gamma2 (intervalPoint (1/4)) ∧
      ¬EqOn gamma1 gamma2 ((intervalOpens 0 1 : TopologicalSpace.Opens (Space 1)) : Set (Space 1)) ∧
      intervalResistance p gamma1 0 1=intervalResistance p gamma2 0 1 ∧
      SameNonlinearDN (intervalOpens 0 1) p gamma1 gamma2
end PalomarPaper
end
