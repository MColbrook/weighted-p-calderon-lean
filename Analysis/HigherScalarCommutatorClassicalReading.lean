module
public import HigherScalarLinearTangentialCommutator
public import ActualNativeClassicalFiniteJets
public import ActualL2FullCommutatorReading
public import FiniteFullClassicalCommutatorHolder

/-! Consequential native/classical higher commutator association.
The ORIGINAL scalar+vector all-H10 equation CONSTRUCTS its differentiated
W(r,2) load. Actual coefficient first rows and the SAME lower unknown
gradient reading give its literal classical value. Actual finite Holder
calculus DERIVES C(r,alpha) of that value, and weak derivative uniqueness
DERIVES EVERY stored native jet. No load regularity/reading/PDE certificate
is supplied. Codex AI; the attributed native and classical commutator,
finite jet Holder and genuine weak uniqueness proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal NNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [Fact (0<n)]

theorem exists_actual_higher_scalar_commutator_classical_holder_reading
    {r : ℕ} (hr : 0<r)
    (A : Fin n→Fin n→W^{r+1,∞}(HalfSpace.upper n))
    (F : Fin n→W^{r+1,2}(HalfSpace.upper n))
    (U : W^{r+2,2}(HalfSpace.upper n))
    (f : W^{r,2}(HalfSpace.upper n))
    (hTrace : lowerOrderCLM (by omega : 1≤r+2) U∈
      (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule)
    (hWeak : ∀ V : H¹₀(HalfSpace.upper n),
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤r+2) U,hTrace⟩ V=
          (∑ i,⟪wkpBaseCoordinateCLM (F i),derivCoordCLM i V⟫_ℝ)+
            ⟪wkpBaseCoordinateCLM f,baseCoordCLM V⟫_ℝ)
    (k : Fin n) (hk : k≠PDE.Common.lastIndex (n := n))
    (O K : Set (ℝ^n)) (hO : IsOpen O) (hK : IsCompact K) (hConv : Convex ℝ K)
    (Da : Fin n→Fin n→ℝ^n→ℝ) (Df G : Fin n→ℝ^n→ℝ) (q : ℝ^n→ℝ)
    (hDa : ∀ i j,ContDiff ℝ r (Da i j))
    (hDf : ∀ i,ContDiff ℝ r (Df i)) (hG : ∀ j,ContDiff ℝ r (G j))
    (hq : ContDiff ℝ r q) (Ca Cf Cg Cq a : NNReal) (ha : a≤1)
    (hDaTop : ∀ i j,HolderOnWith Ca a (iteratedFDeriv ℝ r (Da i j)) K)
    (hDfTop : ∀ i,HolderOnWith Cf a (iteratedFDeriv ℝ r (Df i)) K)
    (hGTop : ∀ j,HolderOnWith Cg a (iteratedFDeriv ℝ r (G j)) K)
    (hqTop : HolderOnWith Cq a (iteratedFDeriv ℝ r q) K)
    (hDaAE : ∀ i j,(wkpCoordinateCLM (firstDerivIndex n (r+1) (by omega) k) (A i j) :
      ℝ^n→ℝ)=ᵐ[domainMeasure n (HalfSpace.upper n∩O)] Da i j)
    (hDfAE : ∀ i,(wkpCoordinateCLM (firstDerivIndex n (r+1) (by omega) k) (F i) :
      ℝ^n→ℝ)=ᵐ[domainMeasure n (HalfSpace.upper n∩O)] Df i)
    (hGAE : ∀ j,(wkpCoordinateCLM (firstDerivIndex n (r+2) (by omega) j) U :
      ℝ^n→ℝ)=ᵐ[domainMeasure n (HalfSpace.upper n∩O)] G j)
    (hqAE : (wkpBaseCoordinateCLM f : ℝ^n→ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n∩O)] q) :
    let T := derivativeWordCLM (n := n) (m := r+2) (r := r+1) (p := 2)
      (Ω := HalfSpace.upper n) [k] (by simp;omega) U
    ∃ hT : lowerOrderCLM (by omega : 1≤r+1) T∈
        (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule,
      ∃ (S : Fin n→W^{r,2}(HalfSpace.upper n)) (C : NNReal),
        (∀ i,ContDiff ℝ r
          (fun x => Df i x-∑ j,Da i j x*G j x-(if i=k then q x else 0)) ∧
          HolderOnWith C a (iteratedFDeriv ℝ r
            (fun x => Df i x-∑ j,Da i j x*G j x-(if i=k then q x else 0))) K) ∧
        (∀ i (α : DerivIndex n r),(wkpCoordinateCLM α (S i) : ℝ^n→ℝ)
          =ᵐ[domainMeasure n (HalfSpace.upper n∩O)]
            fun x => PDE.iteratedPartialDeriv (n := n) α.toList
              (fun y => Df i y-∑ j,Da i j y*G j y-(if i=k then q y else 0)) x) ∧
        ∀ V : H¹₀(HalfSpace.upper n),
          variableCoeffForm
            (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
            ⟨lowerOrderCLM (by omega : 1≤r+1) T,hT⟩ V=
              ∑ i,⟪wkpBaseCoordinateCLM (S i),derivCoordCLM i V⟫_ℝ := by
  classical
  dsimp only
  obtain ⟨hT,S,hS,hEq⟩ :=
    exists_actual_higher_scalar_linear_tangential_commutator hr A F U f hTrace hWeak k hk
  have hBaseS (i : Fin n) :
      wkpBaseCoordinateCLM (S i)=
        wkpCoordinateCLM (firstDerivIndex n (r+1) (by omega) k) (F i)-
          (∑ j,wkpCoordinateCLM (firstDerivIndex n (r+1) (by omega) k) (A i j) •
            wkpCoordinateCLM (firstDerivIndex n (r+2) (by omega) j) U)-
          (if i=k then wkpBaseCoordinateCLM f else 0) := by
    rw [hS i]
    simp only [map_sub,map_sum,apply_ite,map_zero]
    simp only [wkpBaseCoordinate_wkTopProduct]
    simp only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply,
      derivativeWordCLM_apply,derivativeWordIndex_singleton_baseIndex]
    split_ifs <;> rfl
  have hRead := actual_L2_full_commutator_reading O k
    (fun i j => wkpCoordinateCLM (firstDerivIndex n (r+1) (by omega) k) (A i j))
    (fun i => wkpCoordinateCLM (firstDerivIndex n (r+1) (by omega) k) (F i))
    (fun j => wkpCoordinateCLM (firstDerivIndex n (r+2) (by omega) j) U)
    (fun i => wkpBaseCoordinateCLM (S i)) (wkpBaseCoordinateCLM f)
    hBaseS Da Df G q hDaAE hDfAE hGAE hqAE
  obtain ⟨C,hClassical⟩ := exists_actual_finite_full_classical_commutator_top_jet_holder
    r K hK hConv k Da Df G q hDa hDf hG hq Ca Cf Cg Cq a ha hDaTop hDfTop hGTop hqTop
  refine ⟨hT,S,C,hClassical,?_,hEq⟩
  intro i α
  let B := HalfSpace.upper n∩O
  have hB : IsOpen B := (HalfSpace.isOpen_upper (n := n)).inter hO
  have hBaseCondition : ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
      x∈B → wkpBaseCoordinateCLM (S i) x=
        Df i x-∑ j,Da i j x*G j x-(if i=k then q x else 0) := by
    have hVol : ∀ᵐ x ∂(volume : Measure (ℝ^n)),x∈B →
        wkpBaseCoordinateCLM (S i) x=
          Df i x-∑ j,Da i j x*G j x-(if i=k then q x else 0) := by
      apply (ae_restrict_iff' hB.measurableSet).mp
      exact hRead i
    exact ae_restrict_of_ae hVol
  exact actual_native_classical_finite_jet_reading_on_open_room
    hB inter_subset_left (S i) _ (hClassical i).1 hBaseCondition α

end WeightedCalderon.CriticalRegularity
