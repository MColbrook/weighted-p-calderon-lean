module
public import ActualCompactPosDefNativeFiniteMatrix
public import ActualCompactJointScalarFiniteHolderReading
import Mathlib.Tactic
/-! Local genuine smooth matrix coefficients construct a global native C1
elliptic model. Actual compact scalar extension and the accepted true
finite native matrix factory discharge global coefficient regularity.
One SAME local form, all native first jets, real Lipschitz bounds and
top Holder derivative bounds are retained; no model certificate input.
Codex AI; Root's actual compact-joint/native-SPD parents reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ContDiff NNReal ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))
local notation "Ω" => HalfSpace.upper (m+1)

theorem exists_actual_local_smooth_native_C1_matrix
    (P : E) {R : ℝ} (hR : 0<R)
    (K S : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hS : IsOpen S) (hKS : K⊆S)
    (hBall : {x : E | 0≤x (Fin.last m)}∩ball P (4*R)⊆K)
    (a : Fin (m+1)→Fin (m+1)→E→ℝ)
    (ha : ∀ i j,ContDiffOn ℝ ∞ (a i j) S)
    (hPos : ∀ x∈K,Matrix.PosDef (fun i j => a i j x))
    (γ : ℝ≥0) (hγ0 : 0<γ) (hγ1 : γ≤1)
    (A0 : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ Ω)
    (hA0 : ∀ i j,∀ᵐ x ∂domainMeasure (m+1) Ω,x∈K → A0 i j x=a i j x) :
    ∃ (c : ℝ) (g : Fin (m+1)→Fin (m+1)→E→ℝ)
      (B : Fin (m+1)→Fin (m+1)→WkpSpaceOn (m+1) 1 ∞ Ω)
      (CLip : Fin (m+1)→Fin (m+1)→ℝ≥0) (CA : ℝ≥0),
      0<c ∧
      (∀ i j,ContDiff ℝ 1 (g i j)) ∧
      (∀ i j,LipschitzWith (CLip i j) (g i j)) ∧
      (∀ i j (β : DerivIndex (m+1) 1),
        (wkpCoordinateCLM β (B i j) : E→ℝ)=ᵐ[domainMeasure (m+1) Ω]
          fun x => PDE.iteratedPartialDeriv β.toList (g i j) x) ∧
      (∀ i j,(wkpBaseCoordinateCLM (B i j) : E→ℝ)
        =ᵐ[domainMeasure (m+1) Ω] g i j) ∧
      AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (B i j)) c ∧
      (∀ i j,EqOn (g i j) (a i j) (closedBall P R∩{x | 0≤x (Fin.last m)})) ∧
      (∀ i j,HolderOnWith CA γ (iteratedFDeriv ℝ 1 (g i j))
        (closedBall P (R/2)∩{x | 0≤x (Fin.last m)})) ∧
      (∀ i j,∀ᵐ x ∂domainMeasure (m+1) Ω,x∈closedBall P R →
        wkpBaseCoordinateCLM (B i j) x=A0 i j x) ∧
      ∀ U V : H10SpaceOn (m+1) Ω,
        (∀ᵐ x ∂domainMeasure (m+1) Ω,x∉closedBall P R → baseCoordCLM V x=0) →
        variableCoeffForm
          (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (B i j))) U V=
        variableCoeffForm (multiplicationCoefficientOperator A0) U V := by
  classical
  have hIdD : HolderOnWith (0 : ℝ≥0) γ
      (fderiv ℝ (id : E→E)) K := by
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    simp
  have hId : HolderOnWith (0 : ℝ≥0) γ
      (iteratedFDeriv ℝ 1 (id : E→E)) K :=
    (actual_holderOn_iteratedFDeriv_fderiv_iff 0 (id : E→E) K 0 γ).mp
      ((actual_holderOn_iteratedFDeriv_zero_iff
        (fderiv ℝ (id : E→E)) K 0 γ).mpr hIdD)
  have hExt (i j : Fin (m+1)) :=
    exists_actual_finite_holder_joint_scalar_reading_on_compact
      1 K hK hConv (id : E→E) contDiff_id 0 γ hγ0 hγ1 hId
      (a i j) S hS (ha i j) (fun x hx => hKS hx)
  choose ae cost V hae hTop hV hKV hVS hEq using hExt
  let CA : ℝ≥0 := ∑ i,∑ j,cost i j
  have hTopAll (i j : Fin (m+1)) :
      HolderOnWith CA γ (iteratedFDeriv ℝ 1 (ae i j)) K := by
    apply (hTop i j).mono_const
    apply le_trans
      (Finset.single_le_sum (f := fun j => cost i j)
        (fun j _ => show 0≤cost i j from zero_le) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun i => ∑ j,cost i j)
      (fun i _ => show 0≤(∑ j,cost i j : ℝ≥0) from zero_le) (Finset.mem_univ i)
  have hEqK (i j : Fin (m+1)) : EqOn (ae i j) (a i j) K := by
    intro x hx
    exact hEq i j (hKV i j hx)
  have hPosE : ∀ x∈K,Matrix.PosDef (fun i j => ae i j x) := by
    intro x hx
    have hM : (fun i j => ae i j x)=(fun i j => a i j x) :=
      funext (fun i => funext (fun j => hEqK i j hx))
    rw [hM]
    exact hPos x hx
  have hAExt (i j : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure (m+1) Ω,x∈K → A0 i j x=ae i j x := by
    filter_upwards [hA0 i j] with x hx hxK
    exact (hx hxK).trans (hEqK i j hxK).symm
  obtain ⟨c,g,B,CLip,hc,hg,_hCompact,hLip,hRead,hBase,hUE,hClass,hModel,hNative,hForm⟩ :=
    exists_actual_compact_posDef_native_finite_matrix
      (by norm_num : 0<1) P hR K hK hBall ae hae hPosE CA γ hTopAll A0 hAExt
  have hCoreK : closedBall P R∩{x : E | 0≤x (Fin.last m)}⊆K := by
    intro x hx
    apply hBall
    refine ⟨hx.2,?_⟩
    have hd : dist x P≤R := hx.1
    change dist x P<4*R
    linarith
  refine ⟨c,g,B,CLip,CA,hc,hg,hLip,hRead,hBase,hUE,?_,hModel,hNative,hForm⟩
  intro i j x hx
  exact (hClass i j hx).trans (hEqK i j (hCoreK hx))
end WeightedCalderon.CriticalRegularity
