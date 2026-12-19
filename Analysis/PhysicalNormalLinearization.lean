module
public import PDE.Spaces.Sobolev.Boundary.Geometry.SurfaceMeasure
public import Proof.CalderonN.LinearMetric
import Mathlib.Tactic

/-! The actual tangential-plus-transverse derivative is invertible.
A nonzero last component of the constructed normal supplies a direct inverse:
subtract the normal multiple, then use the genuine flat projection. This is
finite-coordinate linear algebra for the shared physical geodesic IFT, not an
assumed chart/inverse certificate. New Codex AI, reusing
the attributed pinned PDEAtlas flat embedding and projection definitions. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

def flatNormalLinearMap (s : X (m+1)) : X m × ℝ →L[ℝ] X (m+1) :=
  (flatEmbeddingContinuousLinearMap (n := m)).comp (ContinuousLinearMap.fst ℝ (X m) ℝ)+
    (ContinuousLinearMap.snd ℝ (X m) ℝ).smulRight s

theorem flatNormalLinearMap_bijective (s : X (m+1)) (hs : s (Fin.last m)≠0) :
    Function.Bijective (flatNormalLinearMap s) := by
  constructor
  · apply (injective_iff_map_eq_zero (flatNormalLinearMap s)).mpr
    rintro ⟨v,t⟩ h
    have ht : t=0 := by
      have he := congrArg (fun x : X (m+1) => x (Fin.last m)) h
      change (flatEmbedding v+t • s) (Fin.last m)=0 at he
      simp only [PiLp.add_apply,flatEmbedding_apply_last,PiLp.smul_apply,
        smul_eq_mul,zero_add] at he
      exact (mul_eq_zero.mp he).resolve_right hs
    have hv : flatEmbedding v=0 := by
      change flatEmbedding v+t • s=0 at h
      simpa only [ht,zero_smul,add_zero] using h
    have hv0 : v=0 := by
      apply (isometry_flatEmbedding (n := m)).injective
      have hz : flatEmbedding (0 : X m)=0 := (flatEmbeddingContinuousLinearMap (n := m)).map_zero
      exact hv.trans hz.symm
    exact Prod.ext hv0 ht
  · intro y
    let t : ℝ := y (Fin.last m)/s (Fin.last m)
    let w : X (m+1) := y-t • s
    have hw : w (Fin.last m)=0 := by
      change y (Fin.last m)-t*s (Fin.last m)=0
      dsimp only [t]
      rw [div_mul_cancel₀ _ hs,sub_self]
    refine ⟨(flatProjection w,t),?_⟩
    change flatEmbedding (flatProjection w)+t • s=y
    rw [flatEmbedding_flatProjection_of_last_eq_zero hw]
    exact sub_add_cancel y (t • s)

theorem physical_normal_linearization_bijective
    (B : X (m+1) →L[ℝ] X (m+1)) (hB : Function.Bijective B)
    (s : X (m+1)) (hs : s (Fin.last m)≠0) :
    Function.Bijective
      ((B.comp (flatEmbeddingContinuousLinearMap (n := m))).comp
          (ContinuousLinearMap.fst ℝ (X m) ℝ)+
        (ContinuousLinearMap.snd ℝ (X m) ℝ).smulRight (B s)) := by
  have he : (B.comp (flatEmbeddingContinuousLinearMap (n := m))).comp
        (ContinuousLinearMap.fst ℝ (X m) ℝ)+
      (ContinuousLinearMap.snd ℝ (X m) ℝ).smulRight (B s)=
      B.comp (flatNormalLinearMap s) := by
    apply ContinuousLinearMap.ext
    intro q
    change B (flatEmbedding q.1)+q.2 • B s=B (flatEmbedding q.1+q.2 • s)
    rw [map_add,map_smul]
  rw [he]
  exact hB.comp (flatNormalLinearMap_bijective s hs)

end WeightedCalderon.GreenSource
