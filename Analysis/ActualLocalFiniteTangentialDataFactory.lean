module
public import ActualFiniteTangentialData
public import ActualLocalHigherScalarSource
/-! Literal finite data from an ACTUAL higher state and its ORIGINAL
LOCAL vector-forcing equation. The full higher flux A DU-F constructs
its genuine W(r,2) scalar divergence. Native locality identifies that
scalar with zero on the original room; the global normalized law is
DERIVED. No global original PDE or scalar-source certificate is input.
Codex AI, reusing attributed higher products, Root's actual higher
flux scalar-source and native weak graph calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [Fact (0<n)]

theorem exists_actual_local_finite_tangential_data
    (r : ℕ) (O K : Set (ℝ^n)) (hO : IsOpen O) (a : NNReal)
    (A : Fin n→Fin n→W^{r+1,∞}(HalfSpace.upper n))
    (F : Fin n→W^{r+1,2}(HalfSpace.upper n))
    (U : W^{r+2,2}(HalfSpace.upper n))
    (hTrace : lowerOrderCLM (by omega : 1≤r+2) U∈
      (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule)
    (hLocal : ∀ V : H¹₀(HalfSpace.upper n),
      (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∉O → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤r+2) U,hTrace⟩ V=
          ∑ i,inner ℝ (wkpBaseCoordinateCLM (F i)) (derivCoordCLM i V))
    (coeff : Fin n→Fin n→ℝ^n→ℝ) (load : Fin n→ℝ^n→ℝ) (θ : ℝ^n→ℝ)
    (hCoeff : ∀ i j,ContDiff ℝ (r+1) (coeff i j))
    (hLoad : ∀ i,ContDiff ℝ (r+1) (load i)) (hθ : ContDiff ℝ (r+1) θ)
    (CA CF Cθ : NNReal)
    (hATop : ∀ i j,HolderOnWith CA a (iteratedFDeriv ℝ (r+1) (coeff i j)) K)
    (hFTop : ∀ i,HolderOnWith CF a (iteratedFDeriv ℝ (r+1) (load i)) K)
    (hθTop : HolderOnWith Cθ a (iteratedFDeriv ℝ (r+1) θ) K)
    (hABase : ∀ i j,(wkpBaseCoordinateCLM (A i j) : ℝ^n→ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n∩O)] coeff i j)
    (hFBase : ∀ i,(wkpBaseCoordinateCLM (F i) : ℝ^n→ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n∩O)] load i)
    (hUBase : (wkpBaseCoordinateCLM U : ℝ^n→ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n∩O)] θ) :
    ∃ d : ActualFiniteTangentialData n r O K a,
      d.A=A ∧ d.F=F ∧ d.U=U ∧ d.coeff=coeff ∧ d.load=load ∧
      d.value=θ ∧ d.scalar=(fun _ => 0) := by
  classical
  let hUpper := HalfSpace.isOpen_upper (n := n)
  let u : H¹₀(HalfSpace.upper n) :=
    ⟨lowerOrderCLM (by omega : 1≤r+2) U,hTrace⟩
  let DU := fun j => derivativeWordCLM (n := n) (m := r+2) (r := r+1) (p := 2)
    (Ω := HalfSpace.upper n) [j] (by simp;omega) U
  let Q : Fin n→W^{r+1,2}(HalfSpace.upper n) := fun i =>
    (∑ j,wkTopProduct (by omega : 0<r+1) hUpper (A i j) (DU j))-F i
  have hDBase (j : Fin n) : wkpBaseCoordinateCLM (DU j)=derivCoordCLM j u := by
    change U.val (derivativeWordIndex [j] _ (baseIndex n (r+1)))=
      (lowerOrderCLM (by omega : 1≤r+2) U).val (singleDerivIndex n j)
    simp only [derivativeWordIndex_singleton_baseIndex,lowerOrderCLM_apply,
      DerivIndex.castOrder_singleDerivIndex]
  have hQB (i : Fin n) : wkpBaseCoordinateCLM (Q i)=
      (∑ j,wkpBaseCoordinateCLM (A i j) • derivCoordCLM j u)-
        wkpBaseCoordinateCLM (F i) := by
    simp only [Q,map_sub,map_sum,wkpBaseCoordinate_wkTopProduct,hDBase]
    rfl
  have hQLocal : ∀ V : H¹₀(HalfSpace.upper n),
      (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∉O → baseCoordCLM V x=0) →
      (∑ i,inner ℝ (wkpBaseCoordinateCLM (Q i)) (derivCoordCLM i V))=
        inner ℝ (0 : DerivLp n 2 (HalfSpace.upper n)) (baseCoordCLM V) := by
    intro V hV
    have h := hLocal V hV
    simp only [variableCoeffForm_apply] at h
    simp only [hQB,inner_sub_left,sum_inner,Finset.sum_sub_distrib,inner_zero_left]
    exact sub_eq_zero.mpr h
  obtain ⟨fbar,hbar,hbarAE,hGlobal⟩ :=
    exists_actual_local_native_higher_flux_scalar_source hUpper hO Q
      (fun i => wkpBaseCoordinateCLM (Q i)) 0
      (fun i => Filter.Eventually.of_forall (fun x _ => rfl)) hQLocal
  have hScalar : (wkpBaseCoordinateCLM fbar : ℝ^n→ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n∩O)] fun _ => 0 := by
    exact hbarAE.trans ((Lp.coeFn_zero ℝ 2 (domainMeasure n (HalfSpace.upper n))).filter_mono
      (ae_mono (domainMeasure_le (show HalfSpace.upper n∩O⊆HalfSpace.upper n from
        inter_subset_left))))
  let d : ActualFiniteTangentialData n r O K a := {
    A := A
    F := F
    f := fbar
    U := U
    trace := hTrace
    weak := by
      intro V
      have h := hGlobal V
      simp only [hQB,inner_sub_left,sum_inner,Finset.sum_sub_distrib] at h
      exact sub_eq_iff_eq_add'.mp h
    coeff := coeff
    load := load
    value := θ
    scalar := fun _ => 0
    coeff_smooth := hCoeff
    load_smooth := hLoad
    value_smooth := hθ
    scalar_smooth := contDiff_const
    Ca := CA
    Cf := CF
    Cu := Cθ
    Cq := 0
    coeff_holder := hATop
    load_holder := hFTop
    value_holder := hθTop
    scalar_holder := by
      have hz : HolderWith (0 : NNReal) a
          (0 : ℝ^n → ContinuousMultilinearMap ℝ (fun _ : Fin r => ℝ^n) ℝ) :=
        HolderWith.zero
      simpa only [iteratedFDeriv_fun_zero] using! hz.holderOnWith (s := K)
    coeff_reading := hABase
    load_reading := hFBase
    value_reading := hUBase
    scalar_reading := hScalar
  }
  exact ⟨d,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end WeightedCalderon.CriticalRegularity
