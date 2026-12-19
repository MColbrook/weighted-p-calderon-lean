module
public import FullHolderNativeH1Reading
public import FullHolderNativeZeroTraceReading
public import ActualNativeW1MatrixFluxEquation
public import PDE.Elliptic.Variational.DivergenceForm
import Mathlib.Tactic
/-! Native coercive kernel uniqueness over an actual FULL FIRST JET and
actual first-jet gradient rows. The native H10 state, flux divergence and
all-H10 energy equation are constructed internally. No Full2/H10 combined
binder, C2 extension, chart2 or Schauder estimate is used. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 50000
set_option maxRecDepth 22000

theorem fullHolder1_closed_scalar_zero_of_native_matrix_divergence_zero
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω]
    (r : EuclideanSpace ℝ (Fin (m+1)) → closure Ω)
    (hR : ∀ x∈Ω,(r x : EuclideanSpace ℝ (Fin (m+1)))=x) (a : ℝ)
    (f : FullHolder1 (closure Ω) (m+1) r Ω hΩ.isOpen a)
    (rows : Fin (m+1) → FullHolder1 (closure Ω) (m+1) r Ω hΩ.isOpen a)
    (hRows : ∀ j,(rows j).val.1=f.val.2 j)
    (Ar dAr : Fin (m+1) → Fin (m+1) → HolderScalar (closure Ω) a)
    (A : Fin (m+1) → Fin (m+1) → WkpSpaceOn (m+1) 1 ∞ Ω)
    (hA : ∀ i j,(wkpBaseCoordinateCLM (A i j) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) Ω]
      fun x => holderScalarValue (closure Ω) (Ar i j) (r x))
    (hdA : ∀ i j,(wkpCoordinateCLM (singleDerivIndex (m+1) i) (A i j) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) Ω]
      fun x => holderScalarValue (closure Ω) (dAr i j) (r x))
    {alphaElliptic : ℝ}
    (hUE : AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (A i j)) alphaElliptic)
    (hZero : ∀ x : closure Ω,
      (x : EuclideanSpace ℝ (Fin (m+1)))∈frontier Ω →
        holderScalarValue (closure Ω) f.val.1 x=0)
    (hDivZero :
      (fun x => ∑ i : Fin (m+1),∑ j : Fin (m+1),
        (holderScalarValue (closure Ω) (dAr i j) (r x)*
            holderScalarValue (closure Ω) (f.val.2 j) (r x)+
          holderScalarValue (closure Ω) (Ar i j) (r x)*
            holderScalarValue (closure Ω) ((rows j).val.2 i) (r x)))
        =ᵐ[domainMeasure (m+1) Ω] fun _ => 0) :
    ∀ x : closure Ω,holderScalarValue (closure Ω) f.val.1 x=0 := by
  classical
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  obtain ⟨W,hWbase,hWgrad⟩ :=
    @fullHolder1_exists_native_H10_of_zero_frontier m Ω hΩ r hR a f hZero
  have hRowExists (j : Fin (m+1)) :
      ∃ G : H1SpaceOn (m+1) Ω,
        ((wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) Ω] fun x =>
            holderScalarValue (closure Ω) (rows j).val.1 (r x)) ∧
        ∀ i : Fin (m+1),
          (wkpCoordinateCLM (singleDerivIndex (m+1) i) G :
              EuclideanSpace ℝ (Fin (m+1)) → ℝ)
            =ᵐ[domainMeasure (m+1) Ω] fun x =>
              holderScalarValue (closure Ω) ((rows j).val.2 i) (r x) :=
    fullHolder1_exists_native_H1_with_rows r hR a (rows j)
  choose G hGbase hGderiv using hRowExists
  have hNativeRows (j : Fin (m+1)) :
      wkpBaseCoordinateCLM (G j)=
        wkpCoordinateCLM (singleDerivIndex (m+1) j)
          (W : H1SpaceOn (m+1) Ω) := by
    apply Lp.ext
    filter_upwards [hGbase j,hWgrad,
      wkpGradientCLM_apply_ae (W : H1SpaceOn (m+1) Ω)] with x hgj hw hwc
    rw [hgj,hRows j]
    have hj := congrArg (fun z : EuclideanSpace ℝ (Fin (m+1)) => z j) hw
    change (wkpGradientCLM (W : H1SpaceOn (m+1) Ω) x) j=
      holderScalarValue (closure Ω) (f.val.2 j) (r x) at hj
    exact hj.symm.trans (hwc j)
  obtain ⟨F,hF,hWeak⟩ :=
    WeightedCalderon.CriticalRegularity.exists_actual_native_W1_matrix_flux_divergence
      hΩ.isOpen A W G hNativeRows
  have hFzero : F=0 := by
    apply Lp.ext
    filter_upwards [hF,
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hA i)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hdA i)),
      ae_all_iff.mpr hGbase,
      ae_all_iff.mpr (fun j => ae_all_iff.mpr (hGderiv j)),hDivZero,
      Lp.coeFn_zero ℝ 2 (domainMeasure (m+1) Ω)]
      with x hfx hax hdax hgbx hgdx hDivx h0x
    calc
      F x = ∑ i : Fin (m+1),∑ j : Fin (m+1),
          (holderScalarValue (closure Ω) (dAr i j) (r x)*
              holderScalarValue (closure Ω) (f.val.2 j) (r x)+
            holderScalarValue (closure Ω) (Ar i j) (r x)*
              holderScalarValue (closure Ω) ((rows j).val.2 i) (r x)) := by
        rw [hfx]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [hax i j,hgdx j i,hdax i j,hgbx j,hRows j]
        ring
      _ = 0 := hDivx
      _ = (0 : DerivLp (m+1) 2 Ω) x := h0x.symm
  let B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ Ω :=
    fun i j => wkpBaseCoordinateCLM (A i j)
  obtain ⟨κ,hκ,hCoer⟩ := variableCoeffForm_isCoercive
    (Nat.succ_pos m) hΩ.bounded (multiplicationCoefficientOperator B)
    (integratedElliptic_multiplication_of_ae B hUE)
  have hWW : variableCoeffForm (multiplicationCoefficientOperator B) W W=0 := by
    simpa only [hFzero,inner_zero_left,neg_zero] using hWeak W
  have hWzero : W=0 := by
    by_contra hW
    have hnW : 0<‖W‖ := norm_pos_iff.mpr hW
    have hCoerZero := (hCoer W).trans hWW.le
    exact (not_lt_of_ge hCoerZero) (mul_pos (mul_pos hκ hnW) hnW)
  have hBaseZero :
      baseRepresentative (W : H1SpaceOn (m+1) Ω)
        =ᵐ[domainMeasure (m+1) Ω] fun _ => 0 := by
    have hClassZero : wkpBaseCoordinateCLM (W : H1SpaceOn (m+1) Ω)=0 := by
      simp [hWzero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure (m+1) Ω)] with x hx
    change wkpBaseCoordinateCLM (W : H1SpaceOn (m+1) Ω) x=0
    rw [hClassZero]
    exact hx
  have hValueZero :
      (fun x => holderScalarValue (closure Ω) f.val.1 (r x))
        =ᵐ[domainMeasure (m+1) Ω] fun _ => 0 :=
    hWbase.symm.trans hBaseZero
  obtain ⟨S,hS,hSc,hSRead,hDSRead⟩ :=
    fullHolder1_exists_actual_compact_C1_scalar r hR a f
  have hSReadR (x : EuclideanSpace ℝ (Fin (m+1))) (hx : x∈Ω) :
      S x=holderScalarValue (closure Ω) f.val.1 (r x) :=
    (hSRead ⟨x,subset_closure hx⟩).trans
      (congrArg (holderScalarValue (closure Ω) f.val.1)
        (Subtype.ext (hR x hx).symm))
  have hSAE : S =ᵐ[domainMeasure (m+1) Ω] (fun _ => (0:ℝ)) := by
    filter_upwards [hValueZero,ae_restrict_mem hΩ.isOpen.measurableSet] with x hx hxΩ
    exact (hSReadR x hxΩ).trans hx
  have hSEq := Measure.eqOn_open_of_ae_eq (μ := volume)
    hSAE hΩ.isOpen hS.continuous.continuousOn continuousOn_const
  have hSClosed := hSEq.closure hS.continuous continuous_const
  intro x
  exact (hSRead x).symm.trans (hSClosed x.property)

end WeightedCalderon.HolderBanach
end
