module
public import ActualLocalLinearTangentialCommutator
import Mathlib.Tactic
/-! The original local scalar equation and the actual H2 graph give the
literal coefficient/weak-Hessian equation almost everywhere on the true room.
Every coefficient product uses its native L-infinity/L2 representative theorem.
The scalar source is never differentiated. Attributed actual H1-flux locality,
native product and Mathlib Lp representative algebra are reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [Fact (0<n)]

theorem actual_local_scalar_H2_hessian_equation
    (A : Fin n→Fin n→WkpSpaceOn n 1 ∞ (HalfSpace.upper n))
    (U : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (hTrace : lowerOrderCLM (by omega : 1≤2) U∈
      wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := HalfSpace.upper n))
    (f : DerivLp n 2 (HalfSpace.upper n))
    (O : Set (ℝ^n)) (hO : IsOpen O)
    (hWeak : ∀ V : H10SpaceOn n (HalfSpace.upper n),
      (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∉O → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U,hTrace⟩ V=⟪f,baseCoordCLM V⟫_ℝ) :
    let DU := fun j => wkpBaseCoordinateCLM (h2FirstDerivativeFamily U j)
    let D2 := fun i j => wkpCoordinateCLM (singleDerivIndex n i) (h2FirstDerivativeFamily U j)
    ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n∩O),
      f x+∑ i,∑ j,
        (wkpBaseCoordinateCLM (A i j) x*D2 i j x+
          wkpCoordinateCLM (singleDerivIndex n i) (A i j) x*DU j x)=0 := by
  classical
  dsimp only
  let hUpper := HalfSpace.isOpen_upper (n := n)
  let u := lowerOrderCLM (by omega : 1≤2) U
  let a := fun i j => wkpBaseCoordinateCLM (A i j)
  let DU := fun j => wkpBaseCoordinateCLM (h2FirstDerivativeFamily U j)
  let D2 := fun i j => wkpCoordinateCLM (singleDerivIndex n i) (h2FirstDerivativeFamily U j)
  let DA := fun i j => wkpCoordinateCLM (singleDerivIndex n i) (A i j)
  let Q : Fin n→HkSpaceOn n 1 (HalfSpace.upper n) := fun i =>
    ∑ j,w1TopMultiplierCLM hUpper (A i j) (h2FirstDerivativeFamily U j)
  have hQB (i : Fin n) : wkpBaseCoordinateCLM (Q i)=
      ∑ j,multiplicationCoefficientOperator a i j
        (wkpCoordinateCLM (singleDerivIndex n j) u) := by
    simp only [Q,map_sum,native_w1Top_product_base,h2FirstDerivativeFamily_base]
    rfl
  have hQLocal (V : H10SpaceOn n (HalfSpace.upper n))
      (hSupport : ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∉O → baseCoordCLM V x=0) :
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ)=
        ⟪f,baseCoordCLM V⟫_ℝ := by
    have h := hWeak V hSupport
    simp only [variableCoeffForm_apply] at h
    simp only [hQB,sum_inner]
    exact h
  obtain ⟨fbar,hbar,hbarAE,_hFull⟩ :=
    exists_actual_local_native_H1_flux_scalar_source hUpper hO Q
      (fun i => wkpBaseCoordinateCLM (Q i)) f
      (fun i => Filter.Eventually.of_forall (fun x _ => rfl)) hQLocal
  let B (i j : Fin n) : DerivLp n 2 (HalfSpace.upper n) :=
    a i j • D2 i j+DA i j • DU j
  have hDQ (i : Fin n) :
      wkpCoordinateCLM (singleDerivIndex n i) (Q i)=∑ j,B i j := by
    simp only [Q,map_sum,native_w1Top_product_coordinate]
    rfl
  have hProd (i j : Fin n) :
      (B i j : ℝ^n→ℝ)=ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun x => a i j x*D2 i j x+DA i j x*DU j x := by
    filter_upwards [Lp.coeFn_add (a i j • D2 i j) (DA i j • DU j),
      Lp.coeFn_lpSMul (r := 2) (a i j) (D2 i j),
      Lp.coeFn_lpSMul (r := 2) (DA i j) (DU j)] with x hadd hleft hright
    change (B i j : DerivLp n 2 (HalfSpace.upper n)) x=_
    change (a i j • D2 i j+DA i j • DU j : DerivLp n 2 (HalfSpace.upper n)) x=_
    rw [hadd]
    simp only [Pi.add_apply]
    rw [hleft,hright]
    rfl
  have hRows (i : Fin n) :
      (wkpCoordinateCLM (singleDerivIndex n i) (Q i) : ℝ^n→ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n)]
      fun x => ∑ j,(a i j x*D2 i j x+DA i j x*DU j x) := by
    rw [hDQ]
    have hSum := Lp.coeFn_fun_finsetSum Finset.univ (fun j => B i j)
    have hAll := ae_all_iff.mpr (fun j => hProd i j)
    filter_upwards [hSum,hAll] with x hs hp
    exact hs.trans (Finset.sum_congr rfl (fun j _ => hp j))
  have hRowsAll := ae_all_iff.mpr hRows
  have hSum := Lp.coeFn_fun_finsetSum Finset.univ
    (fun i => wkpCoordinateCLM (singleDerivIndex n i) (Q i))
  have hNeg := Lp.coeFn_neg
    (∑ i,wkpCoordinateCLM (singleDerivIndex n i) (Q i))
  rw [hbar] at hbarAE
  have hSub : HalfSpace.upper n∩O⊆HalfSpace.upper n := inter_subset_left
  filter_upwards [hbarAE,ae_restrict_of_ae_restrict_of_subset hSub hRowsAll,
    ae_restrict_of_ae_restrict_of_subset hSub hSum,
    ae_restrict_of_ae_restrict_of_subset hSub hNeg] with x hf hr hs hn
  have hSumValue :
      (∑ i,(wkpCoordinateCLM (singleDerivIndex n i) (Q i)) x)=
        ∑ i,∑ j,(a i j x*D2 i j x+DA i j x*DU j x) :=
    Finset.sum_congr rfl (fun i _ => hr i)
  have hEq : -(∑ i,∑ j,(a i j x*D2 i j x+DA i j x*DU j x))=f x := by
    exact (hn.trans (congrArg Neg.neg (hs.trans hSumValue))).symm.trans hf
  change f x+∑ i,∑ j,(a i j x*D2 i j x+DA i j x*DU j x)=0
  linarith
end WeightedCalderon.CriticalRegularity
