module

public import SmoothVectorAlgebra
public import QuadraticDirectionalSobolev
public import SobolevParameterIntegral

/-!
# The actual smooth quadratic difference path and its common compact support
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open scoped ENNReal Sobolev ContDiff Distributions Interval

noncomputable section

variable {n l : ℕ}

def smoothAffineVector (f g : Fin l → CompactScalar n) (p : (ℝ^n) × ℝ) : ℝ^l :=
  (1 - p.2) • smoothVectorValue g p.1 + p.2 • smoothVectorValue f p.1

theorem smoothVectorValue_sub (f g : Fin l → CompactScalar n) :
    smoothVectorValue (f - g) = smoothVectorValue f - smoothVectorValue g :=
  (smoothVectorValueLinear (n := n) (l := l)).map_sub f g

theorem smoothAffineVector_eq_value
    (f g : Fin l → CompactScalar n) (x : ℝ^n) (t : ℝ) :
    smoothAffineVector f g (x,t) = smoothVectorValue ((1 - t) • g + t • f) x := by
  rw [smoothVectorValue_add, smoothVectorValue_smul, smoothVectorValue_smul]
  rfl

theorem smoothAffineVector_eq_affine
    (f g : Fin l → CompactScalar n) (x : ℝ^n) (t : ℝ) :
    smoothAffineVector f g (x,t) =
      smoothVectorValue g x + t • (smoothVectorValue f x - smoothVectorValue g x) := by
  apply PiLp.ext
  intro i
  change (1 - t) * g i x + t * f i x = g i x + t * (f i x - g i x)
  ring

theorem smoothAffineVector_contDiff (f g : Fin l → CompactScalar n) :
    ContDiff ℝ ∞ (smoothAffineVector f g) :=
  ((contDiff_const.sub contDiff_snd).smul
    ((smoothVectorValue_contDiff g).comp contDiff_fst)).add
      (contDiff_snd.smul ((smoothVectorValue_contDiff f).comp contDiff_fst))

def smoothQuadraticPath
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (f g : Fin l → CompactScalar n) (p : (ℝ^n) × ℝ) : ℝ :=
  quadraticScalarDirectional C p.1 (smoothAffineVector f g p)
    (smoothVectorValue (f - g) p.1)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem smoothQuadraticPath_contDiff
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j))
    (f g : Fin l → CompactScalar n) :
    ContDiff ℝ ∞ (smoothQuadraticPath C f g) := by
  have hm : ContDiff ℝ ∞ (fun p : (ℝ^n) × ℝ =>
      ((p.1,smoothAffineVector f g p),smoothVectorValue (f - g) p.1)) :=
    (contDiff_fst.prodMk (smoothAffineVector_contDiff f g)).prodMk
      ((smoothVectorValue_contDiff (f - g)).comp contDiff_fst)
  simpa only [smoothQuadraticPath, Function.comp_def] using!
    (quadraticScalarDirectional_contDiff C hC).comp hm

theorem smoothQuadraticPath_difference
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j))
    (f g : Fin l → CompactScalar n) (x : ℝ^n) :
    quadraticScalarReaction C x (smoothVectorValue f x) -
      quadraticScalarReaction C x (smoothVectorValue g x) =
        ∫ t in (0 : ℝ)..1, smoothQuadraticPath C f g (x,t) := by
  have heq : (fun t : ℝ => quadraticScalarDirectional C x
      (smoothVectorValue g x + t • (smoothVectorValue f x - smoothVectorValue g x))
      (smoothVectorValue f x - smoothVectorValue g x)) =
      (fun t => smoothQuadraticPath C f g (x,t)) := by
    funext t
    unfold smoothQuadraticPath
    rw [smoothAffineVector_eq_affine, smoothVectorValue_sub]
    rfl
  exact (quadraticScalarReaction_sub_eq_integral C hC x
    (smoothVectorValue f x) (smoothVectorValue g x)).trans
      (congrArg (fun h : ℝ → ℝ => ∫ t in (0 : ℝ)..1, h t) heq)

def smoothQuadraticCommonSupport (f g : Fin l → CompactScalar n) : Set (ℝ^n) :=
  tsupport (smoothVectorValue f) ∪ tsupport (smoothVectorValue g)

theorem smoothQuadraticCommonSupport_compact (f g : Fin l → CompactScalar n) :
    IsCompact (smoothQuadraticCommonSupport f g) :=
  (smoothVectorValue_hasCompactSupport f).union (smoothVectorValue_hasCompactSupport g)

theorem quadraticScalarDirectional_zero
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ) (x : ℝ^n) :
    quadraticScalarDirectional C x 0 0 = 0 := by
  simp [quadraticScalarDirectional]

theorem smoothQuadraticPath_zero_outside
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (f g : Fin l → CompactScalar n) (t : ℝ) (x : ℝ^n)
    (hx : x ∉ smoothQuadraticCommonSupport f g) :
    smoothQuadraticPath C f g (x,t) = 0 := by
  have hf : smoothVectorValue f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inl h))
  have hg : smoothVectorValue g x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inr h))
  have hd : smoothVectorValue (f - g) x = 0 := by
    rw [smoothVectorValue_sub]
    change smoothVectorValue f x - smoothVectorValue g x = 0
    rw [hf,hg,sub_self]
  have ha : smoothAffineVector f g (x,t) = 0 := by simp [smoothAffineVector,hf,hg]
  unfold smoothQuadraticPath
  rw [ha,hd]
  exact quadraticScalarDirectional_zero C x


end

end WeightedCalderon.Nonlinear
