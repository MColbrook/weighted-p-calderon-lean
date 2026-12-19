module

public import ChartDatumTangentialBand
public import NativeReferenceRange

/-! Actual local bands for the SAME main and full-normal reference fields.
The genuine local component amplitude controls tangential datum values at
the selected boundary center through the native H2 trace theorem. A fixed
compact-datum derivative budget controls their variation. This derives
both vector bands, retaining sqrt(n), and the identical full normal
coordinate of the two actual native fields. No unknown gradient
continuity, reference annulus or boundary derivative certificate is
supplied. Reuse attributed PDEAtlas component reconstruction and weak
derivative uniqueness; the finite Euclidean norm proof is adapted from
Codex AI's NativeMaximumComponentAmplitude. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem euclidean_norm_le_sqrt_card_mul_of_component_bound {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) (M : ℝ) (hM : 0≤M)
    (hv : ∀ i : Fin n,|v i|≤M) :
    ‖v‖≤Real.sqrt (n : ℝ)*M := by
  have hs : ‖v‖^2≤(n : ℝ)*M^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : Fin n,M^2 := Finset.sum_le_sum (fun i _ =>
        (sq_le_sq₀ (norm_nonneg _) hM).2 (by simpa only [Real.norm_eq_abs] using hv i))
      _ = _ := by simp
  have hr2 : (Real.sqrt (n : ℝ)*M)^2=(n : ℝ)*M^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM)).1
    (hs.trans_eq hr2.symm)

theorem exists_actual_full_normal_reference_local_band {m : ℕ} [Fact (0 < m+1)]
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ,0<C ∧
      ∀ (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))),
      lowerOrderCLM (by omega : 1≤2) W ∈ wkp0SubmoduleOn →
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ (E : Set (EuclideanSpace ℝ (Fin (m+1))))
        (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤),
      tsupport θ.toFun ⊆ E → (∀ x,0≤θ.toFun x ∧ θ.toFun x≤1) →
      ∀ P : EuclideanSpace ℝ (Fin m),θ.toFun (joinTangentialNormal (P,0))=1 →
      ∀ μ : ℝ,0≤μ →
      (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈E →
        |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x|≤μ) →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈E →
        (∀ i : Fin (m+1),|(nativeH1GradientField D (W+H)).val (baseIndex (m+1) 1) x i|≤μ) ∧
        (∀ i : Fin (m+1),|(nativeH1NormalReferenceField D W H (Fin.last m)).val
          (baseIndex (m+1) 1) x i|≤μ+C*dist x (joinTangentialNormal (P,0))) ∧
        ‖(nativeH1GradientField D (W+H)).val (baseIndex (m+1) 1) x‖≤
          Real.sqrt ((m+1 : ℕ) : ℝ)*μ ∧
        ‖(nativeH1NormalReferenceField D W H (Fin.last m)).val (baseIndex (m+1) 1) x‖≤
          Real.sqrt ((m+1 : ℕ) : ℝ)*(μ+C*dist x (joinTangentialNormal (P,0))) ∧
        (nativeH1GradientField D (W+H)).val (baseIndex (m+1) 1) x (Fin.last m)=
          wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x ∧
        (nativeH1NormalReferenceField D W H (Fin.last m)).val (baseIndex (m+1) 1) x (Fin.last m)=
          wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x := by
  classical
  obtain ⟨C,hC,hband⟩ := exists_actual_tangential_datum_local_band f hf hfc
  refine ⟨C,hC,?_⟩
  intro W H hW hH E θ hθE hθ P hθP μ hμ hcap D
  have hd := hband W H hW hH E θ hθE hθ P hθP μ hμ hcap
  have hHi (i : Fin (m+1)) :
      (wkpBaseCoordinateCLM (partialDerivCLM i H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] PDE.partialDeriv i f := by
    rw [native_first_field_base_eq_lower_coordinate]
    exact wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn (HalfSpace.isOpen_upper (m+1))
      (lowerOrderCLM (by omega : 1≤2) H) ((hf.of_le (by simp)).contDiffOn) hH i
  have hp := VectorValued.ofComponentsCLM_coordinate_ae
    (fun i : Fin (m+1) => (partialDerivCLM i (W+H) : WkpSpaceOn (m+1) 1 2 D)) (baseIndex (m+1) 1)
  have hr := VectorValued.ofComponentsCLM_coordinate_ae
    (fun i : Fin (m+1) =>
      (if i=Fin.last m then partialDerivCLM (Fin.last m) (W+H) else partialDerivCLM i H : WkpSpaceOn (m+1) 1 2 D))
    (baseIndex (m+1) 1)
  filter_upwards [hp,hr,ae_all_iff.mpr hHi,ae_all_iff.mpr hcap] with x hpx hrx hHx hcx
  intro hx
  have hpc (i : Fin (m+1)) :
      (nativeH1GradientField D (W+H)).val (baseIndex (m+1) 1) x i=
        wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x := by
    have hh := congrArg (fun v : EuclideanSpace ℝ (Fin (m+1)) => v i) hpx
    simpa only [nativeH1GradientField,PiLp.toLp_apply,wkpBaseCoordinateCLM_apply] using! hh
  have hrc (i : Fin (m+1)) :
      (nativeH1NormalReferenceField D W H (Fin.last m)).val (baseIndex (m+1) 1) x i=
        if i=Fin.last m then wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x
        else wkpBaseCoordinateCLM (partialDerivCLM i H) x := by
    have hh := congrArg (fun v : EuclideanSpace ℝ (Fin (m+1)) => v i) hrx
    rw [nativeH1NormalReferenceField_as_fullNormal]
    by_cases hi : i=Fin.last m <;>
      simpa only [hi,ite_true,ite_false,PiLp.toLp_apply,wkpBaseCoordinateCLM_apply] using! hh
  have hpb (i : Fin (m+1)) :
      |(nativeH1GradientField D (W+H)).val (baseIndex (m+1) 1) x i|≤μ := by
    rw [hpc]
    exact hcx i hx
  have hrb (i : Fin (m+1)) :
      |(nativeH1NormalReferenceField D W H (Fin.last m)).val (baseIndex (m+1) 1) x i|≤
        μ+C*dist x (joinTangentialNormal (P,0)) := by
    rw [hrc]
    by_cases hi : i=Fin.last m
    · rw [if_pos hi]
      exact (hcx (Fin.last m) hx).trans (le_add_of_nonneg_right
        (mul_nonneg hC.le dist_nonneg))
    · rw [if_neg hi,hHx i]
      exact hd i hi x
  refine ⟨hpb,hrb,euclidean_norm_le_sqrt_card_mul_of_component_bound _ μ hμ hpb,
    euclidean_norm_le_sqrt_card_mul_of_component_bound _ _ (by positivity) hrb,hpc _,?_⟩
  rw [hrc,if_pos rfl]

end WeightedCalderon.CriticalRegularity
