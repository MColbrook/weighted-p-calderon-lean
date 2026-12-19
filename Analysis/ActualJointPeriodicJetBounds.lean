module
public import ActualAffineIteratedJetBounds
public import ActualJointScaledPhaseLinear
/-! Full joint derivative bounds for a genuine smooth periodic phase family.
The pullback is (Y,z) |-> F(((hY,Y_b),h),z): spatial directions have
the correct semiclassical scale and ALL state directions are unscaled.
Constants precede h, points, directions and all orders up to r.
Codex AI; compact-period bounds and actual affine derivative calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "A" => (((E×ℝ)×ℝ)×E)

theorem actual_joint_fast_periodic_iteratedFDeriv
    (F : A→V) (T : ℝ)
    (hPeriodic : ∀ h y z s,F (((y,s+T),h),z)=F (((y,s),h),z))
    (k : ℕ) (h : ℝ) (y z : E) (s : ℝ) :
    iteratedFDeriv ℝ k F (((y,s+T),h),z)=
      iteratedFDeriv ℝ k F (((y,s),h),z) := by
  let a : A := (((0,T),0),0)
  have hShift : ∀ q : A,F (a+q)=F q := by
    rintro ⟨⟨⟨y,s⟩,h⟩,z⟩
    simpa only [a,Prod.mk_add_mk,zero_add,add_comm T] using
      hPeriodic h y z s
  simpa only [a,Prod.mk_add_mk,zero_add,add_comm T] using
    WeightedCalderon.actual_iteratedFDeriv_translation_invariant F a hShift k
      (((y,s),h),z)

theorem exists_actual_joint_scaled_periodic_jet_bound
    (b : Fin n) (F : A→V) (hF : ContDiff ℝ ∞ F)
    (T : ℝ) (hT : 0<T)
    (hPeriodic : ∀ h y z s,F (((y,s+T),h),z)=F (((y,s),h),z))
    (K : Set E) (hK : IsCompact K) (delta : ℝ) (r : ℕ) :
    ∃ B : ℝ,0≤B ∧ ∀ h : ℝ,|h|≤1 → ∀ k : ℕ,k≤r →
      ∀ Y : E,h • Y∈K → ∀ z : E,‖z‖≤delta →
        ‖iteratedFDeriv ℝ k
          (fun q : E×E => F (((h • q.1,q.1 b),h),q.2)) (Y,z)‖≤B := by
  classical
  have hOne (w : Fin (r+1)) : ∃ B : ℝ,0≤B ∧
      ∀ h : ℝ,|h|≤1 → ∀ y∈K,∀ z : E,‖z‖≤delta → ∀ s : ℝ,
        ‖iteratedFDeriv ℝ w.val F (((y,s),h),z)‖≤B := by
    let G : ((E×E)×ℝ)×ℝ→(A [×w.val]→L[ℝ]V) := fun q =>
      iteratedFDeriv ℝ w.val F (((q.1.1.1,q.1.2),q.2),q.1.1.2)
    have hG : Continuous G :=
      (hF.continuous_iteratedFDeriv (by simp)).comp
        (((continuous_fst.fst.fst.prodMk continuous_fst.snd).prodMk continuous_snd).prodMk
          continuous_fst.fst.snd)
    obtain ⟨B,hB,hBound⟩ :=
      PeriodicBounds.exists_actual_uniform_fast_phase_bound_on_compact_strip
        (K×ˢclosedBall (0:E) delta) (hK.prod (isCompact_closedBall _ _))
        T hT 1 G hG
        (fun h yz s => actual_joint_fast_periodic_iteratedFDeriv F T hPeriodic
          w.val h yz.1 yz.2 s)
    refine ⟨B,hB,?_⟩
    intro h hh y hy z hz s
    exact hBound h hh (y,z)
      ⟨hy,by simpa only [mem_closedBall,dist_zero_right] using hz⟩ s
  choose B hB hBound using hOne
  refine ⟨∑ w,B w,Finset.sum_nonneg (fun w _ => hB w),?_⟩
  intro h hh k hk Y hY z hz
  let w : Fin (r+1) := ⟨k,by omega⟩
  have hOriginal := hBound w h hh (h • Y) hY z hz (Y b)
  have hAffine := WeightedCalderon.actual_norm_iteratedFDeriv_affine_comp_le
    F hF (actualJointScaledPhaseLinear b h)
    (actualJointScaledPhaseLinear_norm_le_one b h hh) (((0,0),h),0) k (Y,z)
  simp only [actualJointScaledPhaseLinear_apply,Prod.mk_add_mk,zero_add,add_zero]
    at hAffine
  exact hAffine.trans (hOriginal.trans
    (Finset.single_le_sum (fun v _ => hB v) (Finset.mem_univ w)))

end WeightedCalderon.Profile
end
