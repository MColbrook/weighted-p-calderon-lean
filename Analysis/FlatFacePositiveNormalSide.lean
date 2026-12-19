module
public import NativeFlatBoundaryHeightGeometry
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! True flat-face side preservation from the actual positive normal
derivative. The proof uses every genuine vertical segment and the real
mean-value theorem. This intermediate scalar lemma will be applied
after constructing the derivative positivity from a smooth identity
boundary germ. Codex AI; pinned Mathlib
calculus and attributed physical height geometry reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Metric CalderonN
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem flat_face_positive_side_of_positive_normal_derivative
    (P : E) (hP : P (Fin.last m)=0) (R : ℝ) (hR : 0<R)
    (f : E→E) (hf : ContDiffOn ℝ ∞ f (ball P (4*R)))
    (hFace : ∀ y∈ball P (4*R),y (Fin.last m)=0→f y (Fin.last m)=0)
    (hNormal : ∀ y∈ball P (4*R),
      0<(fderiv ℝ f y (EuclideanSpace.single (Fin.last m) 1)) (Fin.last m)) :
    ∀ x∈ball P R,0<x (Fin.last m)→0<f x (Fin.last m) := by
  intro x hx hHeight
  let k : Fin (m+1):=Fin.last m
  let v : E:=EuclideanSpace.single k 1
  let h : ℝ:=x k
  let foot : E:=x-h • v
  let line : ℝ→E:=fun t => foot+t • v
  let ψ : ℝ→ℝ:=fun t => f (line t) k
  have hv : ‖v‖=1:=by simp [v,PiLp.norm_single]
  have hNonneg : 0≤h:=hHeight.le
  have hHeightR : h<R:=by
    have hn:=PiLp.norm_apply_le (x-P) k
    have hPk : P k=0:=hP
    have hn' : h≤dist x P:=by
      have hn0 : |x k|≤dist x P:=by
        simpa only [PiLp.sub_apply,hPk,sub_zero,Real.norm_eq_abs,dist_eq_norm] using hn
      exact (le_abs_self (x k)).trans hn0
    exact hn'.trans_lt hx
  have hFootZero : foot k=0:=by simp [foot,v,h,k]
  have hEnd : line h=x:=by dsimp only [line,foot];abel
  have hDistFoot : dist foot x=h:=by
    rw [dist_eq_norm]
    have he : foot-x=-(h • v):=by dsimp only [foot];abel
    rw [he,norm_neg,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_nonneg hNonneg]
  have hFootDist : dist foot P<2*R:=by
    have hd:=dist_triangle foot x P
    rw [hDistFoot] at hd
    have hdx : dist x P<R:=hx
    linarith only [hd,hHeightR,hdx]
  have hLine {t : ℝ} (ht : t∈Icc 0 h) : line t∈ball P (4*R):=by
    have hd0 : dist (line t) foot=t:=by
      rw [dist_eq_norm]
      have he : line t-foot=t • v:=by dsimp only [line];abel
      rw [he,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_nonneg ht.1]
    have hd:=dist_triangle (line t) foot P
    rw [hd0] at hd
    change dist (line t) P<4*R
    linarith only [hd,hFootDist,ht.2,hHeightR,hR]
  have hDer {t : ℝ} (ht : t∈Icc 0 h) :
      HasDerivAt ψ ((fderiv ℝ f (line t) v) k) t:=by
    have hfD:=(hf.contDiffAt (isOpen_ball.mem_nhds (hLine ht))).differentiableAt (by simp)
    have hPath : HasDerivAt line v t:=by
      convert! ((hasDerivAt_id t).smul_const v).const_add foot using 1 <;>
        simp only [line,id_eq,one_smul]
    have hd:=hfD.hasFDerivAt.comp_hasDerivAt t hPath
    have hc:=(EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd
    convert! hc using 1
  have hCont : ContinuousOn ψ (Icc 0 h):=
    fun t ht => (hDer ht).continuousAt.continuousWithinAt
  have hPos : ∀ t∈interior (Icc 0 h),0<deriv ψ t:=by
    intro t ht
    have hti:=interior_subset ht
    rw [(hDer hti).deriv]
    exact hNormal (line t) (hLine hti)
  have hStrict:=strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) h) hCont hPos
  have hGain:=hStrict (show (0 : ℝ)∈Icc 0 h from ⟨le_rfl,hNonneg⟩)
    (show h∈Icc 0 h from ⟨hNonneg,le_rfl⟩) hHeight
  have hZero : ψ 0=0:=by
    apply hFace
    · simpa only [line,zero_smul,add_zero] using hLine (show (0 : ℝ)∈Icc 0 h from ⟨le_rfl,hNonneg⟩)
    · simpa only [line,zero_smul,add_zero] using hFootZero
  simpa only [hZero,ψ,hEnd,k] using hGain

end WeightedCalderon.PhysicalExterior
