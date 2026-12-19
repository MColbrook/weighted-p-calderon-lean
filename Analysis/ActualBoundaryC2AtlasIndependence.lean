module
public import ActualBoundaryC2ChangeAtlasNorm
public import ActualC2HolderDifferenceNorm
import Mathlib.Tactic
/-! Genuine atlas independence of the FULL actual real C2,alpha boundary
norm topology. The change map is the IDENTITY on all pointwise boundary
functions, is bounded in both directions by constants derived before all
functions, and is a real homeomorphism. No atlas-equivalence certificate
or C3 regularity of the unknown boundary function is assumed.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def actualBoundaryC2AtlasMap
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A B : Boundary.C1ExtensionAtlas (m+1) Ω)
    (hA : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    (hBInv : ∀ i : Fin B.N,ContDiff ℝ ∞ (B.chart i).symm)
    (a : ℝ≥0) (ha : a ≤ 1) (f : ActualBoundaryC2Holder (A := A) (Ω := Ω) a) :
    ActualBoundaryC2Holder (A := B) (Ω := Ω) a := by
  refine ⟨f.1,?_⟩
  obtain ⟨K,_hK,hBound⟩ := exists_actual_boundary_C2_change_atlas_norm_bound A B hA hBInv a ha
  obtain ⟨g,hg,_hgBound⟩ := hBound f
  simpa only [hg] using g.2

theorem actual_boundary_C2_atlas_map_value
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A B : Boundary.C1ExtensionAtlas (m+1) Ω)
    (hA : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    (hBInv : ∀ i : Fin B.N,ContDiff ℝ ∞ (B.chart i).symm)
    (a : ℝ≥0) (ha : a ≤ 1) (f : ActualBoundaryC2Holder (A := A) (Ω := Ω) a) :
    (actualBoundaryC2AtlasMap A B hA hBInv a ha f).1=f.1 := rfl

theorem actual_boundary_C2_atlas_map_affine
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A B : Boundary.C1ExtensionAtlas (m+1) Ω)
    (hA : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    (hBInv : ∀ i : Fin B.N,ContDiff ℝ ∞ (B.chart i).symm)
    (a : ℝ≥0) (ha : a ≤ 1)
    (f h : ActualBoundaryC2Holder (A := A) (Ω := Ω) a) (t : ℝ) :
    actualBoundaryC2AtlasMap A B hA hBInv a ha (actualBoundaryC2HolderAffine (A := A) f h t)=
      actualBoundaryC2HolderAffine (A := B) (actualBoundaryC2AtlasMap A B hA hBInv a ha f)
        (actualBoundaryC2AtlasMap A B hA hBInv a ha h) t := by
  apply Subtype.ext
  rfl

theorem exists_actual_boundary_C2_atlas_map_norm_bound
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A B : Boundary.C1ExtensionAtlas (m+1) Ω)
    (hA : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    (hBInv : ∀ i : Fin B.N,ContDiff ℝ ∞ (B.chart i).symm)
    (a : ℝ≥0) (ha : a ≤ 1) :
    ∃ K : ℝ,0 < K ∧ ∀ f : ActualBoundaryC2Holder (A := A) (Ω := Ω) a,
      actualBoundaryC2HolderNorm (A := B) (actualBoundaryC2AtlasMap A B hA hBInv a ha f)≤
        K*actualBoundaryC2HolderNorm (A := A) f := by
  obtain ⟨K,hK,hBound⟩ := exists_actual_boundary_C2_change_atlas_norm_bound A B hA hBInv a ha
  refine ⟨K,hK,?_⟩
  intro f
  obtain ⟨g,hg,hgBound⟩ := hBound f
  have hEq : actualBoundaryC2AtlasMap A B hA hBInv a ha f=g := by
    apply Subtype.ext
    exact hg.symm
  simpa only [hEq] using hgBound

theorem exists_actual_boundary_C2_atlas_map_lipschitz
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A B : Boundary.C1ExtensionAtlas (m+1) Ω)
    (hA : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    (hBInv : ∀ i : Fin B.N,ContDiff ℝ ∞ (B.chart i).symm)
    (a : ℝ≥0) (ha : a ≤ 1) :
    ∃ K : ℝ≥0,LipschitzWith K (actualBoundaryC2AtlasMap A B hA hBInv a ha) := by
  obtain ⟨K,hK,hBound⟩ := exists_actual_boundary_C2_atlas_map_norm_bound A B hA hBInv a ha
  refine ⟨Real.toNNReal K,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro f h
  rw [Real.coe_toNNReal K hK.le]
  calc
    _=actualBoundaryC2HolderNorm (A := B)
        (actualBoundaryC2HolderAffine (A := B)
          (actualBoundaryC2AtlasMap A B hA hBInv a ha f)
          (actualBoundaryC2AtlasMap A B hA hBInv a ha h) (-1)) :=
      (actual_boundary_C2_holder_difference_norm (A := B) _ _).symm
    _=actualBoundaryC2HolderNorm (A := B)
        (actualBoundaryC2AtlasMap A B hA hBInv a ha (actualBoundaryC2HolderAffine (A := A) f h (-1))) := by
      rw [actual_boundary_C2_atlas_map_affine]
    _≤K*actualBoundaryC2HolderNorm (A := A) (actualBoundaryC2HolderAffine (A := A) f h (-1)) :=
      hBound _
    _=K*dist f h := by rw [actual_boundary_C2_holder_difference_norm (A := A)]

def actualBoundaryC2AtlasHomeomorph
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A B : Boundary.C1ExtensionAtlas (m+1) Ω)
    (hA : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    (hAInv : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i).symm)
    (hB : ∀ i : Fin B.N,ContDiff ℝ ∞ (B.chart i))
    (hBInv : ∀ i : Fin B.N,ContDiff ℝ ∞ (B.chart i).symm)
    (a : ℝ≥0) (ha : a ≤ 1) :
    ActualBoundaryC2Holder (A := A) (Ω := Ω) a ≃ₜ ActualBoundaryC2Holder (A := B) (Ω := Ω) a where
  toFun := actualBoundaryC2AtlasMap A B hA hBInv a ha
  invFun := actualBoundaryC2AtlasMap B A hB hAInv a ha
  left_inv f := Subtype.ext rfl
  right_inv f := Subtype.ext rfl
  continuous_toFun := by
    obtain ⟨K,hK⟩ := exists_actual_boundary_C2_atlas_map_lipschitz A B hA hBInv a ha
    exact hK.continuous
  continuous_invFun := by
    obtain ⟨K,hK⟩ := exists_actual_boundary_C2_atlas_map_lipschitz B A hB hAInv a ha
    exact hK.continuous

theorem actual_boundary_C2_atlas_homeomorph_value
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A B : Boundary.C1ExtensionAtlas (m+1) Ω)
    (hA : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    (hAInv : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i).symm)
    (hB : ∀ i : Fin B.N,ContDiff ℝ ∞ (B.chart i))
    (hBInv : ∀ i : Fin B.N,ContDiff ℝ ∞ (B.chart i).symm)
    (a : ℝ≥0) (ha : a ≤ 1) (f : ActualBoundaryC2Holder (A := A) (Ω := Ω) a) :
    (actualBoundaryC2AtlasHomeomorph A B hA hAInv hB hBInv a ha f).1=f.1 := rfl

end WeightedCalderon.CriticalRegularity
