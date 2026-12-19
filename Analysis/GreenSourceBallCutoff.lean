module

public import GreenCutoffSourceLocal
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A genuine fixed smooth cutoff and its actual far/commutator sources.
The error vanishes on the whole plateau by a proved constant germ.
No source regularity or support assertion is supplied as a certificate.
Codex AI; Mathlib bump (Apache-2.0) and
pinned OpenAICalderon cutoff commutator (BSD-3-Clause). -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Set Filter Metric
open CalderonN
open scoped ContDiff Topology Matrix.Norms.Elementwise

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

def unitGreenBump (n : ℕ) : ContDiffBump (0 : X n) :=
  ⟨1/4,1/2,by norm_num,by norm_num⟩

def unitGreenCutoff (n : ℕ) : X n → ℝ := unitGreenBump n

theorem unitGreenCutoff_smooth : ContDiff ℝ ∞ (unitGreenCutoff n) :=
  (unitGreenBump n).contDiff

theorem unitGreenCutoff_compact : HasCompactSupport (unitGreenCutoff n) :=
  (unitGreenBump n).hasCompactSupport

theorem unitGreenCutoff_tsupport :
    tsupport (unitGreenCutoff n) ⊆ ball (0 : X n) (3/4) := by
  rw [show tsupport (unitGreenCutoff n) = closedBall (0 : X n) (1/2) from
    (unitGreenBump n).tsupport_eq]
  exact closedBall_subset_ball (by norm_num)

theorem unitGreenCutoff_one_germ {x : X n} (hx : x ∈ ball (0 : X n) (1/4)) :
    unitGreenCutoff n =ᶠ[nhds x] (fun _ => (1 : ℝ)) :=
  (unitGreenBump n).eventuallyEq_one_of_mem_ball hx

def unitGreenFarSource (f : X n → ℝ) (x : X n) : ℝ :=
  f x - unitGreenCutoff n x * f x

theorem unitGreenFarSource_smooth {f : X n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (unitGreenFarSource f) :=
  hf.sub (unitGreenCutoff_smooth.mul hf)

theorem unitGreenFarSource_compact {f : X n → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (unitGreenFarSource f) :=
  hf.mono (fun x hx hfx => hx (by simp only [unitGreenFarSource,hfx,mul_zero,sub_self]))

theorem unitGreenFarSource_tsupport (f : X n → ℝ) :
    tsupport (unitGreenFarSource f) ⊆ tsupport f := by
  apply closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  by_contra hn
  apply hx
  simp only [unitGreenFarSource,image_eq_zero_of_notMem_tsupport hn,mul_zero,sub_self]

theorem unitGreenFarSource_plateau (f : X n → ℝ) :
    Disjoint (ball (0 : X n) (1/4)) (tsupport (unitGreenFarSource f)) := by
  apply disjoint_left.mpr
  intro x hx hxs
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hxs
  filter_upwards [unitGreenCutoff_one_germ hx] with z hz
  simp only [unitGreenFarSource,hz,one_mul,sub_self,Pi.zero_apply]

theorem unitGreenCutoffError_compact (a : X n → Mat n) (b : X n → ℝ) :
    HasCompactSupport (greenSourceCutoffError a (unitGreenCutoff n) b) :=
  (unitGreenCutoff_compact (n := n)).of_isClosed_subset
    (isClosed_tsupport _) (greenSourceCutoffError_tsupport_subset a _ b)

theorem unitGreenCutoffError_plateau (a : X n → Mat n) (b : X n → ℝ) :
    Disjoint (ball (0 : X n) (1/4))
      (tsupport (greenSourceCutoffError a (unitGreenCutoff n) b)) := by
  apply disjoint_left.mpr
  intro x hx hxs
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hxs
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  exact greenSourceCutoffError_eq_zero (unitGreenCutoff_one_germ hz)

end WeightedCalderon.GreenSource
end
