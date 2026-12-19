module
public import ActualNativeNormalFluxDerivative
public import ActualNativeH1GradientLocality
public import NativeContinuousGradientClassicalScalar
/-! Tangential first weak derivatives of an H1 flux and its ORIGINAL scalar
divergence source construct the missing normal gradient of the actual normal
flux component. The same continuous scalar reading is then genuinely C1 by
native restriction and weak-to-classical mollification. No normal derivative,
full gradient, or scalar differentiability certificate is supplied.
Attributed PDEAtlas/Mathlib and project native source/locality proofs reused;
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def actualNormalFluxRecoveredGradient {n : ℕ} (normal : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (H : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if k=normal then -f x-∑ i : Fin n,if i=normal then 0 else H i i x
    else H k normal x

theorem actual_native_normal_flux_classical_of_tangential_rows {n : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hS : IsOpen S)
    (Q : Fin n → WkpSpaceOn n 1 2 Ω) (f : DerivLp n 2 Ω) (normal : Fin n)
    (hWeak : ∀ V : Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω,x ∉ S → baseCoordCLM V x=0) →
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ)=⟪f,baseCoordCLM V⟫_ℝ)
    (v f0 : EuclideanSpace ℝ (Fin n) → ℝ)
    (hv : Continuous v) (hf0 : Continuous f0)
    (hBase : (wkpBaseCoordinateCLM (Q normal) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (Ω∩S)] v)
    (hF : (f : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n (Ω∩S)] f0)
    (H : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hHC : ∀ k,k ≠ normal → ∀ i,Continuous (H k i))
    (hTangential : ∀ k,k ≠ normal → ∀ i,
      (wkpCoordinateCLM (singleDerivIndex n k) (Q i) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (Ω∩S)] H k i) :
    ContDiffOn ℝ 1 v (Ω∩S) ∧
      ∀ x ∈ Ω∩S,HasFDerivAt v
        (innerSL ℝ (WithLp.toLp 2 (fun k => actualNormalFluxRecoveredGradient normal f0 H k x))) x := by
  classical
  let G := actualNormalFluxRecoveredGradient normal f0 H
  have hGN : G normal=(fun x => -f0 x-∑ i : Fin n,if i=normal then 0 else H i i x) := by
    funext x
    exact if_pos rfl
  have hGT : ∀ k,k ≠ normal → G k=H k normal := by
    intro k hk
    funext x
    exact if_neg hk
  have hTerms : ∀ i : Fin n,Continuous (fun x => if i=normal then 0 else H i i x) := by
    intro i
    by_cases hi : i=normal
    · simpa only [hi,ite_true] using (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)))
    · simpa only [hi,ite_false] using hHC i hi i
  have hSum : Continuous (fun x => ∑ i : Fin n,if i=normal then 0 else H i i x) :=
    continuous_finsetSum _ (fun i hi => hTerms i)
  have hG : ∀ k,Continuous (G k) := by
    intro k
    by_cases hk : k=normal
    · subst k
      rw [hGN]
      exact hf0.neg.sub hSum
    · rw [hGT k hk]
      exact hHC k hk normal
  have hDiag : ∀ᵐ x ∂domainMeasure n (Ω∩S),∀ i : Fin n,
      (if i=normal then 0 else wkpCoordinateCLM (singleDerivIndex n i) (Q i) x)=
        (if i=normal then 0 else H i i x) := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : i=normal
    · exact Eventually.of_forall (fun x => by simp only [hi,ite_true])
    · exact (hTangential i hi i).mono (fun x hx => by simp only [hi,ite_false,hx])
  have hNormal := actual_native_normal_flux_derivative_of_local_weak_equation hΩ hS Q f normal hWeak
  have hRows : ∀ k,(wkpCoordinateCLM (singleDerivIndex n k) (Q normal) :
      EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n (Ω∩S)] G k := by
    intro k
    by_cases hk : k=normal
    · subst k
      rw [hGN]
      filter_upwards [hNormal,hF,hDiag] with x hx hf hd
      change wkpCoordinateCLM (singleDerivIndex n normal) (Q normal) x=
        -f0 x-∑ i : Fin n,if i=normal then 0 else H i i x
      rw [hx,hf]
      congr 1
      exact Finset.sum_congr rfl (fun i hi => hd i)
    · rw [hGT k hk]
      exact hTangential k hk normal
  have hD : IsOpen (Ω∩S) := hΩ.inter hS
  let U := restrictCLM hD.measurableSet inter_subset_left (Q normal)
  have hUB : (wkpBaseCoordinateCLM U : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (Ω∩S)] v :=
    (restrictCLM_apply_ae hD.measurableSet inter_subset_left (Q normal) (baseIndex n 1)).trans hBase
  have hUG : ∀ k,G k =ᵐ[domainMeasure n (Ω∩S)]
      wkpCoordinateCLM (singleDerivIndex n k) U := by
    intro k
    exact ((restrictCLM_apply_ae hD.measurableSet inter_subset_left
      (Q normal) (singleDerivIndex n k)).trans (hRows k)).symm
  exact actual_native_scalar_classical_of_continuous_representatives hD U v G hv hG hUB.symm hUG

end WeightedCalderon.CriticalRegularity
