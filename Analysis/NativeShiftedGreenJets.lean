module
public import NativeAffineGreenJetBounds
public import Proof.CalderonN.GreenCross
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! Positive-order derivatives from genuine affine germs after a constant shift.
The original function's derivatives are identified; no jet certificate is assumed.
The logarithm ratio and metric Laplacian identities are kernel-checked algebra.
Mathlib Apache-2.0; CalderonN coordinate/product operators BSD-3-Clause.
New proof assembly: Codex AI. No general-metric logarithmic bound is claimed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Filter Set CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem native_iteratedFDeriv_add_const
    (H : E → ℝ) (hH : ContDiff ℝ ∞ H) (c : ℝ)
    (k : ℕ) (hk : k≠0) (p : E) :
    iteratedFDeriv ℝ k (fun z => H z+c) p=iteratedFDeriv ℝ k H p := by
  change iteratedFDeriv ℝ k (H+(fun _ : E => c)) p=_
  rw [iteratedFDeriv_add_apply ((hH.of_le (by simp)).contDiffAt) contDiffAt_const]
  simp only [iteratedFDeriv_const_of_ne hk,Pi.zero_apply,add_zero]

theorem native_iteratedFDeriv_of_shifted_affine_germ
    (f H : E → ℝ) (hH : ContDiff ℝ ∞ H)
    (p : E) (s : ℝ) (hs : 0<s) (c : ℝ)
    (he : H =ᶠ[𝓝 (0 : E)] fun z => f (p+s • z)+c)
    (k : ℕ) (hk : k≠0) :
    iteratedFDeriv ℝ k f p=(s⁻¹)^k • iteratedFDeriv ℝ k H 0 := by
  let K : E → ℝ := fun z => H (s⁻¹ • (z-p))
  have hK : ContDiff ℝ ∞ K :=
    hH.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hc : Continuous (fun z : E => s⁻¹ • (z-p)) :=
    (continuous_id.sub continuous_const).const_smul _
  have ht : Tendsto (fun z : E => s⁻¹ • (z-p)) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self,smul_zero] using hc.continuousAt.tendsto (x := p)
  have heP : K =ᶠ[𝓝 p] fun z => f z+c := by
    filter_upwards [he.comp_tendsto ht] with z hz
    exact hz.trans (congrArg (fun q => f q+c) (by rw [smul_inv_smul₀ hs.ne']; abel))
  have heQ : (fun z : E => K z+(-c)) =ᶠ[𝓝 p] f := by
    filter_upwards [heP] with z hz
    rw [hz]
    ring
  exact ((heQ.iteratedFDeriv ℝ k).eq_of_nhds).symm.trans
    ((native_iteratedFDeriv_add_const K hK (-c) k hk p).trans
      (native_iteratedFDeriv_inverse_affine H hH p s k))

theorem native_log_distance_ratio_bound
    (d e : ℝ) (hd : 0<d) (he : 0<e) (hl : d/2≤e) (hu : e≤2*d) :
    |Real.log e-Real.log d|≤Real.log 2 := by
  have hlo := Real.log_le_log (by positivity : 0<d/2) hl
  have hup := Real.log_le_log he hu
  rw [Real.log_div hd.ne' (by norm_num)] at hlo
  rw [Real.log_mul (by norm_num : (2 : ℝ)≠0) hd.ne'] at hup
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem native_coordDeriv_add_const {n : ℕ}
    (i : I n) (f : X n → ℝ) (c : ℝ) :
    coordDeriv i (fun z => f z+c)=coordDeriv i f := by
  funext x
  unfold coordDeriv
  rw [fderiv_add_const]

theorem native_laplace_add_const {n : ℕ}
    (g : MetricField n) (f : X n → ℝ) (c : ℝ) (x : X n) :
    laplace g (fun z => f z+c) x=laplace g f x := by
  unfold laplace
  simp only [native_coordDeriv_add_const]

theorem native_productSolution_add_const {n : ℕ}
    {g₁ g₂ : MetricField n} {U : Set (X n × X n)} {F : X n × X n → ℝ}
    (hF : ProductSolutionOn g₁ g₂ U F) (c : ℝ) :
    ProductSolutionOn g₁ g₂ U (fun z => F z+c) := by
  refine ⟨hF.1.add contDiffOn_const,?_,?_⟩
  · intro q hq
    change laplace g₁ (fun x => F (x,q.2)+c) q.1=0
    rw [native_laplace_add_const]
    exact hF.2.1 q hq
  · intro q hq
    change laplace g₂ (fun y => F (q.1,y)+c) q.2=0
    rw [native_laplace_add_const]
    exact hF.2.2 q hq

end WeightedCalderon.DistributionRegularity
