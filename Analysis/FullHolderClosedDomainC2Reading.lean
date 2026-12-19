module
public import FullHolderClosedDomainC1Reading
/-! An actual full C2alpha closed jet constructs ONE compact ambient C2
scalar, with every actual first/second coordinate derivative matching on
the entire closure. No supplied ambient higher jet or extension premise.
PDEAtlas finite reflection and Mathlib scalar Tietze are reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000

theorem coordinateDifferential_apply_single {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n,g j •
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
        (EuclideanSpace.single i 1)=g i := by
  simp [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    EuclideanSpace.coe_proj,Pi.single_apply]

theorem fullHolder2_exists_actual_compact_C2_scalar
    {n : ℕ} [Fact (0<n)] {U : Set (EuclideanSpace ℝ (Fin n))}
    [hU : SobolevSpace.Boundary.C1ExtensionAtlas n U]
    (hChart : ∀ i,ContDiff ℝ 2 (hU.chart i))
    (hInv : ∀ i,ContDiff ℝ 2 (hU.chart i).symm)
    (r : EuclideanSpace ℝ (Fin n) → closure U)
    (hR : ∀ x∈U,(r x : EuclideanSpace ℝ (Fin n))=x)
    (a : ℝ) (f : FullHolder2 (closure U) n r U hU.isOpen a) :
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 F ∧ HasCompactSupport F ∧
      (∀ x : closure U,F x=holderScalarValue (closure U) f.val.1 x) ∧
      (∀ x : closure U,fderiv ℝ F x=
        ∑ i : Fin n,holderScalarValue (closure U) (f.val.2.1 i) x •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∧
      (∀ (x : closure U) (i : Fin n),
        fderiv ℝ (fun y => fderiv ℝ F y (EuclideanSpace.single i 1)) x=
          ∑ j : Fin n,holderScalarValue (closure U) (f.val.2.2 i j) x •
            (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) := by
  classical
  let f1 : FullHolder1 (closure U) n r U hU.isOpen a :=
    ⟨(f.val.1,f.val.2.1),f.property.1⟩
  obtain ⟨F,hF,hFc,hFRead,hFDRead⟩ :=
    fullHolder1_exists_actual_compact_C1_scalar r hR a f1
  have hRows (i : Fin n) :
      ∃ Q : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 Q ∧ HasCompactSupport Q ∧
        (∀ x : closure U,Q x=holderScalarValue (closure U) (f.val.2.1 i) x) ∧
        (∀ x : closure U,fderiv ℝ Q x=
          ∑ j : Fin n,holderScalarValue (closure U) (f.val.2.2 i j) x •
            (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) := by
    let fi : FullHolder1 (closure U) n r U hU.isOpen a :=
      ⟨(f.val.2.1 i,f.val.2.2 i),ClosedSubmodule.mem_iInf.mp f.property.2 i⟩
    exact fullHolder1_exists_actual_compact_C1_scalar r hR a fi
  choose Q hQC hQc hQRead hQDRead using hRows
  let D : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun x =>
    ∑ i : Fin n,Q i x • EuclideanSpace.proj i
  have hDC : ContDiff ℝ 1 D := by
    apply ContDiff.sum
    intro i hi
    exact (hQC i).smul contDiff_const
  have hDRead (x : closure U) : D x=
      ∑ i : Fin n,holderScalarValue (closure U) (f.val.2.1 i) x •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    Finset.sum_congr rfl (fun i hi => by rw [hQRead i x])
  have hFder : ∀ x∈U,HasFDerivAt F (D x) x := by
    intro x hx
    have he : D x=fderiv ℝ F x :=
      (hDRead ⟨x,subset_closure hx⟩).trans (hFDRead ⟨x,subset_closure hx⟩).symm
    rw [he]
    exact (hF.differentiable (by norm_num) x).hasFDerivAt
  obtain ⟨K,hK,hKc,hKF⟩ :=
    SobolevSpace.Extension.C1.exists_contDiff_succ_extension_of_jet 1
      hChart hInv hF hDC hFder
  have hKFcl : ∀ x∈closure U,K x=F x :=
    closure_minimal hKF (isClosed_eq hK.continuous hF.continuous)
  have hKD : ∀ x∈U,fderiv ℝ K x=D x := by
    intro x hx
    have heq : K=ᶠ[𝓝 x] F := by
      filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      exact hKF hy
    exact ((hFder x hx).congr_of_eventuallyEq heq).fderiv
  have hKDcl : ∀ x∈closure U,fderiv ℝ K x=D x :=
    closure_minimal hKD
      (isClosed_eq (hK.continuous_fderiv (by norm_num)) hDC.continuous)
  let PK (i : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => fderiv ℝ K y (EuclideanSpace.single i 1)
  have hPK (i : Fin n) : ContDiff ℝ 1 (PK i) :=
    (hK.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hPKQ (i : Fin n) : ∀ x∈U,PK i x=Q i x := by
    intro x hx
    change fderiv ℝ K x (EuclideanSpace.single i 1)=_
    rw [hKD x hx]
    exact coordinateDifferential_apply_single (fun j => Q j x) i
  have hDPKQ (i : Fin n) : ∀ x∈U,fderiv ℝ (PK i) x=fderiv ℝ (Q i) x := by
    intro x hx
    have heq : PK i=ᶠ[𝓝 x] Q i := by
      filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      exact hPKQ i y hy
    exact heq.fderiv_eq
  have hDPKQcl (i : Fin n) : ∀ x∈closure U,
      fderiv ℝ (PK i) x=fderiv ℝ (Q i) x :=
    closure_minimal (hDPKQ i)
      (isClosed_eq ((hPK i).continuous_fderiv (by norm_num))
        ((hQC i).continuous_fderiv (by norm_num)))
  refine ⟨K,hK,hKc,?_,?_,?_⟩
  · intro x
    exact (hKFcl x x.property).trans (hFRead x)
  · intro x
    exact (hKDcl x x.property).trans (hDRead x)
  · intro x i
    exact (hDPKQcl i x x.property).trans (hQDRead i x)

end WeightedCalderon.HolderBanach
end
