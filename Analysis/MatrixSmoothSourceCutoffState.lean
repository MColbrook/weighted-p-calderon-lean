module

public import MatrixSourceClassical
public import SmoothMatrixTests

/-! Construct a genuine globally smooth cutoff state for the ACTUAL generic
matrix inverse of every smooth compact source. It agrees with the SAME original
inverse on the stated annular open set and solves the literal source equation
on the actual cutoff support. Interior regularity, AE gradient identification
and true smooth plateaux discharge all state/regularity/equation obligations.
No desired state or source-equation certificate is a premise.
AI-author Codex AI; prior PDEAtlas/Mathlib and attributed
OpenAICalderon regularity, germ and cutoff tools are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology
open SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.LinearizedLocal
open CalderonN CalderonN.Elliptic CalderonN.Elliptic.CutoffCommutator

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem exists_matrixSource_global_cutoff_state
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (V : Set E) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVΩ : closure V ⊆ (Ω : Set E))
    (U : Set E) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hUV : closure U ⊆ V)
    (χ : E → ℝ) (hχc : HasCompactSupport χ) (hχV : tsupport χ ⊆ V)
    (φ : 𝓓((⊤ : Opens E),ℝ)) :
    ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧
      b =ᵐ[SobolevSpace.domainMeasure n U]
        (wkpBaseCoordinateCLM
          ((matrixDirichletSource hn hΩb A hA
            (nativeCompactTestSource (Ω : Set E) φ)).val) : E → ℝ) ∧
      EqOn (fun x => -Lop a b x) (φ : E → ℝ) (tsupport χ) := by
  letI : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  obtain ⟨f,hf,hrep⟩ := matrixSource_exists_smooth_test Ω hn hΩb A hA a
    (fun i j => (ha i j).contDiffOn) hArep V hV hVc hVΩ φ
  let u := (matrixDirichletSource hn hΩb A hA
    (nativeCompactTestSource (Ω : Set E) φ)).val
  let hVO : V ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  let uV := restrictCLM hV.measurableSet hVO u
  have hbase : (wkpBaseCoordinateCLM uV : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n V]
        (wkpBaseCoordinateCLM u : E → ℝ) := by
    simpa only [wkpBaseCoordinateCLM,wkpCoordinateCLM_apply] using
      restrictCLM_apply_ae hV.measurableSet hVO u (baseIndex n 1)
  have heq := (matrixDirichletSource_interiorWeak Ω hn hΩb A hA
    (nativeCompactTestSource (Ω : Set E) φ)).restrict hV hVO
  have hforcing : (restrictDerivLp hVO
      (nativeCompactTestSource (Ω : Set E) φ) : E → ℝ)
        =ᵐ[SobolevSpace.domainMeasure n V] φ :=
    (restrictDerivLp_apply_ae hVO (nativeCompactTestSource (Ω : Set E) φ)).trans
      (ae_mono (domainMeasure_le hVO) (nativeCompactTestSource_ae (Ω : Set E) φ))
  have hpde := matrix_weak_representative_classical_source V hV
    (fun i j => restrictDerivLp hVO (A i j)) a
    (fun i j => (ha i j).contDiffOn)
    (fun i j => (restrictDerivLp_apply_ae hVO (A i j)).trans
      (ae_mono (domainMeasure_le hVO) (hArep i j)))
    (restrictDerivLp hVO (nativeCompactTestSource (Ω : Set E) φ)) uV heq
    f φ hf (hrep.trans hbase.symm) φ.continuous.continuousOn hforcing
  let K : Set E := closure U ∪ tsupport χ
  have hK : IsCompact K := hUc.union hχc
  have hKV : K ⊆ V := union_subset hUV hχV
  obtain ⟨η,hη,_hηc,hηV,hηOne⟩ := exists_plateau_cutoff hV hK hKV
  let b : E → ℝ := fun x => η x*f x
  refine ⟨b,contDiff_cutoff_product V hV η f hη hηV hf,?_,?_⟩
  · filter_upwards [ae_mono (domainMeasure_le (subset_closure.trans hUV)) hrep,
      ae_restrict_mem hU.measurableSet] with x hx hxU
    have hηx : η x = 1 := (hηOne x (Or.inl (subset_closure hxU))).eq_of_nhds
    simpa only [b,hηx,one_mul] using hx
  · intro x hx
    change -Lop a b x = φ x
    have hbf : b =ᶠ[𝓝 x] f :=
      (hηOne x (Or.inr hx)).mono (fun y hy => by simp only [b,hy,one_mul])
    rw [Lop_congr_of_eventuallyEq a hbf]
    exact hpde x (hχV hx)


end WeightedCalderon.DistributionRegularity
end
