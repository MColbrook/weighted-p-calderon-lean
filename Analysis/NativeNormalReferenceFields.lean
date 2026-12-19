module

public import NativeNaturalNormalEquation
public import NativeVectorFluxChain
public import ShiftedChartTangentialTrace

/-! Actual native gradient and normal-reference fields for nonconstant datum.
From genuine H2 graphs W,H, scalar derivative graphs construct the full
vector field D(W+H) and the reference (D_n W)e_n+DH. EVERY weak row of
the reference is identified by the real component reconstruction and Lp
algebra. The exact input component difference is zero in the normal
direction and D_iW transversely. Thus a real zero Dirichlet trace for W
DERIVES actual H10 of EVERY input difference on the flat halfspace.
No reference/gradient/trace-composition identity or unknown regularity
certificate is supplied. This is native functional scope, not a curved
reference equation or boundary regularity conclusion.
Reuse attributed PDEAtlas actual component reconstruction, weak H2
partial derivatives, tangential H10 and Mathlib Lp linear algebra.
New construction Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

def nativeH1GradientField {n : ℕ} (D : Opens (EuclideanSpace ℝ (Fin n)))
    (V : WkpSpaceOn n 2 2 D) : W^{1,2}(D; EuclideanSpace ℝ (Fin n)) :=
  VectorValued.ofComponentsCLM (fun i : Fin n => partialDerivCLM i V)

def nativeH1NormalReferenceField {n : ℕ} (D : Opens (EuclideanSpace ℝ (Fin n)))
    (W H : WkpSpaceOn n 2 2 D) (k : Fin n) : W^{1,2}(D; EuclideanSpace ℝ (Fin n)) :=
  VectorValued.ofComponentsCLM (fun i : Fin n =>
    (if i=k then partialDerivCLM k W else 0)+partialDerivCLM i H)

theorem nativeH1NormalReferenceField_coordinate_ae {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n))) (W H : WkpSpaceOn n 2 2 D)
    (k : Fin n) (a : DerivIndex n 1) :
    ((nativeH1NormalReferenceField D W H k).val a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n D] fun x =>
        EuclideanSpace.single k (wkpCoordinateCLM a (partialDerivCLM k W) x)+
          WithLp.toLp 2 (fun i : Fin n => wkpCoordinateCLM a (partialDerivCLM i H) x) := by
  let L := fun i : Fin n => (if i=k then partialDerivCLM k W else 0)+partialDerivCLM i H
  have hL (i : Fin n) : (wkpCoordinateCLM a (L i) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n D] fun x =>
        (if i=k then wkpCoordinateCLM a (partialDerivCLM k W) x else 0)+
          wkpCoordinateCLM a (partialDerivCLM i H) x := by
    by_cases hi : i=k
    · subst i
      simp only [L,ite_true,map_add]
      exact Lp.coeFn_add _ _
    · simp only [L,if_neg hi,zero_add]
      exact Filter.EventuallyEq.rfl
  filter_upwards [VectorValued.ofComponentsCLM_coordinate_ae L a,ae_all_iff.mpr hL] with x hx hLx
  change (VectorValued.ofComponentsCLM L).val a x=_
  change (VectorValued.ofComponentsCLM L).val a x=_ at hx
  rw [hx]
  apply PiLp.ext
  intro i
  simpa only [wkpCoordinateCLM_apply,PiLp.add_apply,PiLp.single_apply] using! hLx i

theorem nativeH1GradientField_base_ae {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n))) (V : WkpSpaceOn n 2 2 D) :
    ((nativeH1GradientField D V).val (baseIndex n 1) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n D] wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) V) := by
  filter_upwards [VectorValued.ofComponentsCLM_coordinate_ae
    (fun i : Fin n => partialDerivCLM i V) (baseIndex n 1),
    wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) V)] with x hx hg
  change (VectorValued.ofComponentsCLM (fun i : Fin n => partialDerivCLM i V)).val (baseIndex n 1) x=_
  rw [hx]
  apply PiLp.ext
  intro i
  exact (congrArg (fun q : DerivLp n 2 D => q x)
    (native_H2_partial_base_eq_lower_derivative V i)).trans (hg i).symm

theorem nativeH1NormalReferenceField_base_ae {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n))) (W H : WkpSpaceOn n 2 2 D) (k : Fin n) :
    ((nativeH1NormalReferenceField D W H k).val (baseIndex n 1) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n D] fun x =>
        EuclideanSpace.single k (wkpBaseCoordinateCLM (partialDerivCLM k W) x)+
          wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) x := by
  filter_upwards [nativeH1NormalReferenceField_coordinate_ae D W H k (baseIndex n 1),
    wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) H)] with x hx hg
  rw [hx]
  congr 1
  apply PiLp.ext
  intro i
  exact (congrArg (fun q : DerivLp n 2 D => q x)
    (native_H2_partial_base_eq_lower_derivative H i)).trans (hg i).symm

theorem nativeH1NormalReferenceField_component_difference {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n))) (W H : WkpSpaceOn n 2 2 D)
    (k i : Fin n) :
    VectorValued.componentCLM i (nativeH1GradientField D (W+H))-
      VectorValued.componentCLM i (nativeH1NormalReferenceField D W H k)=
        if i=k then 0 else partialDerivCLM i W := by
  simp only [nativeH1GradientField,nativeH1NormalReferenceField,
    VectorValued.componentCLM_ofComponentsCLM,map_add]
  by_cases hi : i=k
  · subst i
    simp only [ite_true,sub_self]
  · simp only [if_neg hi,zero_add,add_sub_cancel_right]

theorem native_halfspace_normal_reference_input_difference_mem_H10 {m : ℕ}
    [Fact (0 < m+1)]
    (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (htrace : lowerOrderCLM (by omega : 1 ≤ 2) W ∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1))) :
    let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
      ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
    ∀ i : Fin (m+1),VectorValued.componentCLM i (nativeH1GradientField D (W+H))-
      VectorValued.componentCLM i (nativeH1NormalReferenceField D W H (Fin.last m)) ∈
        wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1)) := by
  intro D i
  rw [nativeH1NormalReferenceField_component_difference]
  by_cases hi : i=Fin.last m
  · rw [if_pos hi]
    exact Submodule.zero_mem _
  · rw [if_neg hi]
    apply halfspace_H2_tangential_partial_mem_H10 W htrace i
    simpa only [PDE.Common.lastIndex,Fin.last,Nat.add_sub_cancel] using hi

end WeightedCalderon.CriticalRegularity
