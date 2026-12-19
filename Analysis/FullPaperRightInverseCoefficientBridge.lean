module
public import production_contract_full.RightInverseVocabulary
public import FullPaperCellSourceBridge
public import ActualConjugatedFullCoefficientRightInverse
/-! Literal second-order coefficients and formal adjoints of the retained
uniform family. Only ordinary coefficient data are exposed; all source proofs
retain their attribution. New Mathlib-only adapter: Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def ofNativeFamilyCoefficients {n : ℕ}
    (W : WeightedCalderon.Friedrichs.UniformEllipticFamily n)
    (s : WeightedCalderon.Friedrichs.SmallParameter W.radius) : SecondOrderCoefficients n :=
  ⟨W.coefficient s (.inl ()),fun i => W.coefficient s (.inr (.inl i)),
    fun i j => W.coefficient s (.inr (.inr (i,j))),
    W.smooth s _,fun i => W.smooth s _,fun i j => W.smooth s _⟩
def nativeRightInverseCoefficients {n : ℕ}
    (W : WeightedCalderon.Friedrichs.UniformEllipticFamily n) (h : ℝ) :
    SecondOrderCoefficients n :=
  if hh : 0<h ∧ h≤W.radius then ofNativeFamilyCoefficients W ⟨h,hh⟩
  else ⟨0,fun _ => 0,fun _ _ => 0,contDiff_const,fun _ => contDiff_const,
    fun _ _ => contDiff_const⟩
theorem rightInverse_coordinatePartial_eq_atlas {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin n) (f : Space n → E) : coordinatePartial i f=PDE.partialDeriv i f := rfl
theorem rightInverse_nativeMultiplier_coe {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}
    (c : Space n → ℝ) (hc : ContDiff ℝ ∞ c) (φ : SmoothTest Ω) :
    ((WeightedCalderon.CompactTest.multiplier c hc φ) : Space n → ℝ)=
      (fun x => c x*φ x) := rfl
theorem nativeRightInverseCoefficients_eq {n : ℕ}
    (W : WeightedCalderon.Friedrichs.UniformEllipticFamily n)
    (h : ℝ) (hh : 0<h) (hh0 : h≤W.radius) :
    nativeRightInverseCoefficients W h=ofNativeFamilyCoefficients W ⟨h,hh,hh0⟩ := by
  simp only [nativeRightInverseCoefficients,dif_pos (show 0<h ∧ h≤W.radius from ⟨hh,hh0⟩)]

theorem secondOrderApply_eq_nativeFamily {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)}
    (W : WeightedCalderon.Friedrichs.UniformEllipticFamily n)
    (s : WeightedCalderon.Friedrichs.SmallParameter W.radius)
    (φ : SmoothTest Ω) (x : Space n) :
    secondOrderApply (s : ℝ) (ofNativeFamilyCoefficients W s) (φ : Space n → ℝ) x=
      WeightedCalderon.Friedrichs.familyTestOperator W s φ x := by
  symm
  simpa only [WeightedCalderon.Friedrichs.familyTestOperator,secondOrderApply,
    ofNativeFamilyCoefficients,rightInverse_coordinatePartial_eq_atlas] using
      WeightedCalderon.Profile.secondOrderTestOperator_apply_atlas (s : ℝ)
        (W.coefficient s (.inl ())) (W.smooth s _)
        (fun i => W.coefficient s (.inr (.inl i))) (fun i => W.smooth s _)
        (fun i j => W.coefficient s (.inr (.inr (i,j)))) (fun i j => W.smooth s _) φ x

theorem secondOrderFormalAdjoint_eq_nativeFamily {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)}
    (W : WeightedCalderon.Friedrichs.UniformEllipticFamily n)
    (s : WeightedCalderon.Friedrichs.SmallParameter W.radius)
    (φ : SmoothTest Ω) (x : Space n) :
    secondOrderFormalAdjoint (s : ℝ) (ofNativeFamilyCoefficients W s)
      (φ : Space n → ℝ) x=WeightedCalderon.Friedrichs.familyTestAdjoint W s φ x := by
  simp only [WeightedCalderon.Friedrichs.familyTestAdjoint,
    WeightedCalderon.CompactTest.fullCoefficientTestAdjoint,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,FunLike.coe_add,FunLike.coe_sub,FunLike.coe_smul,FunLike.coe_sum,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,
    WeightedCalderon.Profile.coordinateTestDerivative_eq_atlas,
    rightInverse_nativeMultiplier_coe,
    WeightedCalderon.CompactTest.multiplier_apply,smul_eq_mul,
    secondOrderFormalAdjoint,ofNativeFamilyCoefficients,rightInverse_coordinatePartial_eq_atlas]

theorem quadraticPhase_eq_native {n : ℕ} (K : ℝ) :
    quadraticPhase (n:=n) K=WeightedCalderon.CompactTest.quadraticPhase K 0 := by
  funext x
  simp only [quadraticPhase,WeightedCalderon.CompactTest.quadraticPhase,
    WeightedCalderon.Profile.waveCoordinate_apply]
  ring

theorem conjugatedSecondOrderAdjoint_eq_nativeFamily {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space (n+2))}
    (W : WeightedCalderon.Friedrichs.UniformEllipticFamily (n+2))
    (s : WeightedCalderon.Friedrichs.SmallParameter W.radius) (K : ℝ)
    (φ : SmoothTest Ω) (x : Space (n+2)) :
    conjugatedSecondOrderAdjoint K (s : ℝ) (ofNativeFamilyCoefficients W s)
      (φ : Space (n+2) → ℝ) x=
      WeightedCalderon.CompactTest.exponentialConjugation
        (WeightedCalderon.CompactTest.quadraticPhase K 0)
        (WeightedCalderon.CompactTest.quadraticPhase_contDiff K 0)
        (WeightedCalderon.Friedrichs.familyTestAdjoint W s) φ x := by
  let ψ : SmoothTest Ω := WeightedCalderon.CompactTest.exponentialMultiplier
    (WeightedCalderon.CompactTest.quadraticPhase K 0)
    (WeightedCalderon.CompactTest.quadraticPhase_contDiff K 0) φ
  have hψ : (ψ : Space (n+2) → ℝ)=
      (fun z => Real.exp (WeightedCalderon.CompactTest.quadraticPhase K 0 z)*φ z) := rfl
  have hstar := secondOrderFormalAdjoint_eq_nativeFamily W s ψ x
  rw [hψ] at hstar
  rw [conjugatedSecondOrderAdjoint,quadraticPhase_eq_native,
    WeightedCalderon.CompactTest.exponentialConjugation_apply]
  change Real.exp (-WeightedCalderon.CompactTest.quadraticPhase K 0 x)*
      secondOrderFormalAdjoint (s : ℝ) (ofNativeFamilyCoefficients W s)
        (fun z => Real.exp (WeightedCalderon.CompactTest.quadraticPhase K 0 z)*φ z) x=
    Real.exp (-WeightedCalderon.CompactTest.quadraticPhase K 0 x)*
      WeightedCalderon.Friedrichs.familyTestAdjoint W s ψ x
  exact congrArg (fun v : ℝ =>
    Real.exp (-WeightedCalderon.CompactTest.quadraticPhase K 0 x)*v) hstar

end PalomarPaper
