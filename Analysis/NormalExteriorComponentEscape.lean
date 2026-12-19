module
public import CompactNormalIntervalClosure
public import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic

/-! Every component of the bounded outer normal support room that meets the
physical half-strip contains a genuine OPEN ball outside the closure of that
half-strip. The SAME normal fibre continues to time -3 delta/4, inside the
larger room (-7 delta/8,0). This is the geometric zero-region input for the
actual supported-space gradient kernel/Poincare argument, not an assumed
component-accessibility certificate. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem normal_exterior_component_has_open_zero_region
    {Q Y : Type*} [TopologicalSpace Q] [CompactSpace Q] [MetricSpace Y]
    [LocallyConnectedSpace Y]
    (E : Q × ℝ → Y) (δ : ℝ) (hδ : 0<δ)
    (hV : IsOpen (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (H : ((univ : Set Q) ×ˢ Ioo (-δ) δ) ≃ₜ
      (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (hH : ∀ q,(H q : Y)=E (q : Q × ℝ))
    (q : Q × ℝ) (hq : q∈((univ : Set Q) ×ˢ Ioo (-δ/2) 0)) :
    let A := E '' ((univ : Set Q) ×ˢ Ioo (-7*δ/8) 0)
    let O := E '' ((univ : Set Q) ×ˢ Ioo (-δ/2) 0)
    let C := connectedComponentIn A (E q)
    IsOpen C ∧ IsConnected C ∧ E q∈C ∧ C⊆A ∧
      ∃ ε : ℝ,0<ε ∧ ball (E (q.1,-3*δ/4)) ε⊆C \ closure O := by
  let V : Set (Q × ℝ) := univ ×ˢ Ioo (-δ) δ
  let A : Set Y := E '' ((univ : Set Q) ×ˢ Ioo (-7*δ/8) 0)
  let O : Set Y := E '' ((univ : Set Q) ×ˢ Ioo (-δ/2) 0)
  let C : Set Y := connectedComponentIn A (E q)
  have hA : IsOpen A := normal_time_image_isOpen E δ hV H hH (-7*δ/8) 0 (by
    intro t ht
    constructor <;> linarith [ht.1,ht.2])
  have hxA : E q∈A := ⟨q,⟨mem_univ _,by linarith [hq.2.1],hq.2.2⟩,rfl⟩
  have hC : IsOpen C := hA.connectedComponentIn
  have hConn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hxA
  have hxC : E q∈C := mem_connectedComponentIn hxA
  have hCA : C⊆A := connectedComponentIn_subset A (E q)
  have hf : Continuous (fun p : V => E (p : Q × ℝ)) := by
    have hEq : (fun p : V => E (p : Q × ℝ)) = fun p : V => (H p : Y) :=
      funext fun p => (hH p).symm
    rw [hEq]
    exact continuous_subtype_val.comp H.continuous
  have hE : ContinuousOn E V := continuousOn_iff_continuous_restrict.mpr hf
  let K : Set (Q × ℝ) := ({q.1} : Set Q) ×ˢ Icc (-3*δ/4) q.2
  have hKV : K⊆V := by
    intro p hp
    refine ⟨mem_univ _,?_,?_⟩ <;> linarith [hp.2.1,hp.2.2,hq.2.2]
  have hKConn : IsPreconnected (E '' K) :=
    (isPreconnected_singleton.prod isPreconnected_Icc).image E (hE.mono hKV)
  have hxK : E q∈E '' K := ⟨q,⟨by simp,by constructor <;> linarith [hq.2.1]⟩,rfl⟩
  have hyK : E (q.1,-3*δ/4)∈E '' K :=
    ⟨(q.1,-3*δ/4),⟨by simp,le_rfl,by linarith [hq.2.1]⟩,rfl⟩
  have hKA : E '' K⊆A := by
    rintro y ⟨p,hp,rfl⟩
    refine ⟨p,⟨mem_univ _,?_,?_⟩,rfl⟩ <;> linarith [hp.2.1,hp.2.2,hq.2.2]
  have hyC : E (q.1,-3*δ/4)∈C :=
    hKConn.subset_connectedComponentIn hxK hKA hyK
  have hyNot : E (q.1,-3*δ/4)∉closure O := by
    rw [normal_time_interval_closure E δ H hH (-δ/2) 0
      (by linarith) (by linarith) hδ]
    rintro ⟨p,hp,hpE⟩
    have hpV : p∈V :=
      ⟨mem_univ _,lt_of_lt_of_le (by linarith) hp.2.1,
        lt_of_le_of_lt hp.2.2 hδ⟩
    have hyV : (q.1,-3*δ/4)∈V := ⟨mem_univ _,by constructor <;> linarith⟩
    have ht := congrArg Prod.snd (normal_time_image_injective E δ H hH hpV hyV hpE)
    change p.2= -3*δ/4 at ht
    linarith [hp.2.1]
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp
    (hC.inter isClosed_closure.isOpen_compl) _ ⟨hyC,hyNot⟩
  exact ⟨hC,hConn,hxC,hCA,ε,hε,hBall⟩

end WeightedCalderon.GreenSource
