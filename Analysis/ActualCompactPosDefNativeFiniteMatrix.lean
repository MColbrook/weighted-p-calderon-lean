module
public import NativeFiniteUpperEllipticMatrix
public import ActualLocalMatrixFormCongruence
public import CompactPositiveMatrixEllipticity
public import ActualFiniteClosedHalfballJetAgreement
/-! Actual finite native elliptic models from compact pointwise positivity.
Uniform coercivity is DERIVED from genuine compact extrema. Real Ck
reflection and scalar convex gluing construct the global coefficient model;
all native W(k,infinity) jets and global Lipschitz bounds follow from the
actual compact perturbation. Actual top Holder bounds are preserved on a
smaller true closed core by actual jet agreement. The ORIGINAL local form
is retained for EVERY supported H10 test. No desired model certificate.
Codex AI; attributed PDEAtlas/Mathlib and reviewed project compact
matrix, finite reflection, native graph and genuine locality proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open SobolevSpace.Trace.HalfSpace
open scoped ContDiff ENNReal Sobolev InnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m k : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))
local notation "Ω" => HalfSpace.upper (m+1)

theorem exists_actual_compact_posDef_native_finite_matrix
    (hk : 0 < k) (P : X) {R : ℝ} (hR : 0 < R)
    (K : Set X) (hK : IsCompact K) (hBall : {x : X | 0 ≤ x (Fin.last m)}∩ball P (4*R) ⊆ K)
    (a : Fin (m+1) → Fin (m+1) → X → ℝ)
    (ha : ∀ i j,ContDiff ℝ k (a i j))
    (hPos : ∀ x∈K,Matrix.PosDef (fun i j => a i j x))
    (CA α : ℝ≥0)
    (hTop : ∀ i j,HolderOnWith CA α (iteratedFDeriv ℝ k (a i j)) K)
    (A0 : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ Ω)
    (hA0 : ∀ i j,∀ᵐ x ∂domainMeasure (m+1) Ω,x∈K → A0 i j x=a i j x) :
    ∃ (c : ℝ) (g : Fin (m+1) → Fin (m+1) → X → ℝ)
      (B : Fin (m+1) → Fin (m+1) → W^{k,∞}(Ω))
      (CLip : Fin (m+1) → Fin (m+1) → ℝ≥0),
      0 < c ∧
      (∀ i j,ContDiff ℝ k (g i j)) ∧
      (∀ i j,HasCompactSupport (fun x => g i j x-(if i=j then c else 0))) ∧
      (∀ i j,LipschitzWith (CLip i j) (g i j)) ∧
      (∀ i j (β : DerivIndex (m+1) k),
        (wkpCoordinateCLM β (B i j) : X → ℝ) =ᵐ[domainMeasure (m+1) Ω]
          fun x => PDE.iteratedPartialDeriv β.toList (g i j) x) ∧
      (∀ i j,(wkpBaseCoordinateCLM (B i j) : X → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] g i j) ∧
      AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (B i j)) c ∧
      (∀ i j,EqOn (g i j) (a i j)
        (closedBall P R∩{x | 0 ≤ x (Fin.last m)})) ∧
      (∀ i j,HolderOnWith CA α (iteratedFDeriv ℝ k (g i j))
        (closedBall P (R/2)∩{x | 0 ≤ x (Fin.last m)})) ∧
      (∀ i j,∀ᵐ x ∂domainMeasure (m+1) Ω,x∈closedBall P R →
        (wkpBaseCoordinateCLM (B i j) : X → ℝ) x=A0 i j x) ∧
      ∀ U V : H¹₀(Ω),
        (∀ᵐ x ∂domainMeasure (m+1) Ω,x∉closedBall P R → baseCoordCLM V x=0) →
        variableCoeffForm
          (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (B i j))) U V=
        variableCoeffForm (multiplicationCoefficientOperator A0) U V := by
  classical
  let M (x : X) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun i j => a i j x
  have hMc : ContinuousOn M K := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (ha i j).continuous.continuousOn
  obtain ⟨c,upper,hEll⟩ :=
    WeightedCalderon.DistributionRegularity.exists_uniformlyEllipticOn_of_compact_posDef
      K hK M hMc hPos
  have hLowerK : ∀ x∈K,∀ ξ : Fin (m+1) → ℝ,
      c*∑ i,(ξ i)^2 ≤ ∑ i,∑ j,a i j x*ξ j*ξ i := by
    intro x hx ξ
    have hh := hEll.lower_bound hx (WithLp.toLp 2 ξ)
    have hnorm : ‖(WithLp.toLp 2 ξ : X)‖^2=∑ i,(ξ i)^2 := by
      simpa only [PiLp.toLp_apply] using
        EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 ξ : X)
    have hquad : (M x).toQuadraticForm' (WithLp.toLp 2 ξ)=
        ∑ i,∑ j,a i j x*ξ j*ξ i := by
      simp only [M,Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,
        Matrix.toLinearMap₂'_apply',dotProduct,Matrix.mulVec,PiLp.toLp_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hnorm,hquad] at hh
    exact hh
  have hCoreK : closedBall P R∩{x : X | 0 ≤ x (Fin.last m)} ⊆ K := by
    intro x hx
    apply hBall
    refine ⟨?_,?_⟩
    · simpa [PDE.Common.lastIndex,Fin.last] using hx.2
    · have hd : dist x P ≤ R := hx.1
      change dist x P < 4*R
      linarith only [hd,hR]
  have hLower : ∀ x∈Ω∩ball P (3*R),∀ ξ : Fin (m+1) → ℝ,
      c*∑ i,(ξ i)^2 ≤ ∑ i,∑ j,a i j x*ξ j*ξ i := by
    intro x hx ξ
    have hxK : x ∈ K := by
      apply hBall
      refine ⟨?_,?_⟩
      · have hu := hx.1
        change 0 < x (PDE.Common.lastIndex (n := m+1)) at hu
        exact hu.le
      · have hd : dist x P < 3*R := hx.2
        change dist x P < 4*R
        linarith only [hd,hR]
    exact hLowerK x hxK ξ
  obtain ⟨g,hg,hCompact,hEq,hLowerg⟩ :=
    exists_actual_relative_upper_elliptic_matrix_extension
      k P hR a (fun i j => (ha i j).contDiffOn) c hLower
  obtain ⟨B,CLip,hLip,hRead,hBase,hNative⟩ :=
    exists_actual_native_finite_upper_elliptic_matrix hk g hg
      (fun i j => if i=j then c else 0) hCompact hEll.pos hLowerg
  have hClassEq (i j : Fin (m+1)) : EqOn (g i j) (a i j)
      (closedBall P R∩{x : X | 0 ≤ x (Fin.last m)}) := by
    intro x hx
    apply hEq i j
    refine ⟨?_,hx.1⟩
    simpa [PDE.Common.lastIndex,Fin.last] using hx.2
  have hModelTop (i j : Fin (m+1)) :
      HolderOnWith CA α (iteratedFDeriv ℝ k (g i j))
        (closedBall P (R/2)∩{x : X | 0 ≤ x (Fin.last m)}) := by
    exact actual_finite_closed_halfball_top_holder_transfer k P hR (by linarith)
      (a i j) (g i j) (ha i j) (hg i j) (hClassEq i j).symm CA α
      ((hTop i j).mono hCoreK)
  have hEqual (i j : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure (m+1) Ω,x∈closedBall P R →
        (wkpBaseCoordinateCLM (B i j) : X → ℝ) x=A0 i j x := by
    filter_upwards [hBase i j,hA0 i j,
      ae_restrict_mem (HalfSpace.isOpen_upper (n := m+1)).measurableSet]
      with x hbase h0 hu
    intro hx
    have hH : 0 ≤ x (Fin.last m) := by
      change 0 < x (PDE.Common.lastIndex (n := m+1)) at hu
      simpa [PDE.Common.lastIndex,Fin.last] using hu.le
    exact hbase.trans ((hClassEq i j ⟨hx,hH⟩).trans (h0 (hCoreK ⟨hx,hH⟩)).symm)
  refine ⟨c,g,B,CLip,hEll.pos,hg,hCompact,hLip,hRead,hBase,hNative,
    hClassEq,hModelTop,hEqual,?_⟩
  intro U V hV
  exact actual_local_native_matrix_form_congr
    (HalfSpace.isOpen_upper (n := m+1)).measurableSet
    (fun i j => wkpBaseCoordinateCLM (B i j)) A0 (closedBall P R)
    hEqual U V hV

end WeightedCalderon.CriticalRegularity
