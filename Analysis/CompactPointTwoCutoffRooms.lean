module
public import DistinctPointTwoCutoffRooms
public import SourceExtension

/-! Actual disjoint WHOLE COMPACT-SOURCE room / observation-point room and FOUR
native cutoff geometry inside ANY
given true open observation region. Every plateau, support, compact closure,
separation and range is CONSTRUCTED from the actual compact source set, separated point and open
set. The source set can be empty or disconnected. This is output geometry, not a desired kernel/Green/collar certificate.
Codex AI; pinned separated neighborhoods and the
attributed real compact smooth cutoff theorem are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_compact_point_two_cutoff_rooms
    (D : SmoothBoundedDomain (m+1))
    (T : Set (Space (m+1))) (hT : IsOpen T) (hTD : T⊆D.carrier)
    (S : Set (Space (m+1))) (hS : IsCompact S) (hST : S⊆T)
    (x : Space (m+1)) (hx : x∈T) (hxS : x∉S) :
    ∃ (χ η ρ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
      (V W : Opens (Space (m+1))) (Z : Set (Space (m+1))) (hZ : IsOpen Z)
      (V1 W1 : Opens (Space (m+1))),
      (V : Set (Space (m+1)))⊆D.carrier ∧
      (W : Set (Space (m+1)))⊆D.carrier ∧
      (V : Set (Space (m+1)))∪(W : Set (Space (m+1)))⊆T ∧
      EqOn χ.toFun (fun _ => 1) (V : Set (Space (m+1))) ∧
      EqOn χ.toFun (fun _ => 0) (W : Set (Space (m+1))) ∧
      EqOn η.toFun (fun _ => 0) (V : Set (Space (m+1))) ∧
      EqOn η.toFun (fun _ => 1) (W : Set (Space (m+1))) ∧
      (∀ z,χ.toFun z*η.toFun z=0) ∧
      tsupport ρ.toFun⊆(V : Set (Space (m+1)))∪(W : Set (Space (m+1))) ∧
      EqOn ρ.toFun (fun _ => 1) Z ∧ tsupport ψ.toFun⊆Z ∧
      x∈V1 ∧ S⊆(W1 : Set (Space (m+1))) ∧
      (V1 : Set (Space (m+1)))⊆V ∧ (W1 : Set (Space (m+1)))⊆W ∧
      EqOn ψ.toFun (fun _ => 1) (V1 : Set (Space (m+1))) ∧
      EqOn ψ.toFun (fun _ => 1) (W1 : Set (Space (m+1))) ∧
      IsCompact (closure (V1 : Set (Space (m+1)))) ∧
      IsCompact (closure (W1 : Set (Space (m+1)))) ∧
      closure (V1 : Set (Space (m+1)))⊆T ∧
      closure (W1 : Set (Space (m+1)))⊆T ∧
      Disjoint (closure (V1 : Set (Space (m+1))))
        (closure (W1 : Set (Space (m+1)))) ∧
      ∀ z,χ.toFun z∈Icc (0 : ℝ) 1 ∧ η.toFun z∈Icc (0 : ℝ) 1 ∧
        ρ.toFun z∈Icc (0 : ℝ) 1 ∧ ψ.toFun z∈Icc (0 : ℝ) 1 := by
  have hSO : S⊆T∩({x} : Set (Space (m+1)))ᶜ := by
    intro z hz
    refine ⟨hST hz,?_⟩
    intro hzx
    exact hxS ((mem_singleton_iff.mp hzx) ▸ hz)
  obtain ⟨P,hP,hSP,hPsub,_hPc⟩ := exists_open_between_and_isCompact_closure hS
    (hT.inter isClosed_singleton.isOpen_compl) hSO
  have hxP : x∈T∩(closure P)ᶜ :=
    ⟨hx,fun hxp => (hPsub hxp).2 (mem_singleton x)⟩
  obtain ⟨O,hO,hxO',hOsub,_hOc⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton (hT.inter isClosed_closure.isOpen_compl)
      (singleton_subset_iff.mpr hxP)
  have hxO : x∈O := hxO' (mem_singleton x)
  have hSep : Disjoint (closure O) (closure P) :=
    Set.disjoint_left.mpr fun z hzO hzP => (hOsub hzO).2 hzP
  obtain ⟨χ0,V0,hχ,hχc,hχO,hV0,hxV,hV0O,hχone,hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      ({x} : Set (Space (m+1))) (T∩O) isCompact_singleton (hT.inter hO)
        (singleton_subset_iff.mpr ⟨hx,hxO⟩)
  obtain ⟨η0,W0,hη,hηc,hηP,hW0,hyW,hW0P,hηone,hηrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      S (T∩P) hS (hT.inter hP)
        (fun z hz => ⟨hST hz,hSP hz⟩)
  let V : Opens (Space (m+1)) := ⟨V0,hV0⟩
  let W : Opens (Space (m+1)) := ⟨W0,hW0⟩
  let K : Set (Space (m+1)) := ({x} : Set (Space (m+1)))∪S
  have hK : IsCompact K := isCompact_singleton.union hS
  have hKRooms : K⊆V0∪W0 := by
    rintro z (hz|hz)
    · exact Or.inl (hxV hz)
    · exact Or.inr (hyW hz)
  obtain ⟨ρ0,Z,hρ,hρc,hρRooms,hZ,hKZ,_hZRooms,hρone,hρrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      K (V0∪W0) hK (hV0.union hW0) hKRooms
  obtain ⟨ψ0,Z1,hψ,hψc,hψZ,hZ1,hKZ1,_hZ1Z,hψone,hψrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact K Z hK hZ hKZ
  let χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨χ0,hχ,hχc,subset_univ _⟩
  let η : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨η0,hη,hηc,subset_univ _⟩
  let ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨ρ0,hρ,hρc,subset_univ _⟩
  let ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨ψ0,hψ,hψc,subset_univ _⟩
  let V1 : Opens (Space (m+1)) := ⟨V0∩Z1,hV0.inter hZ1⟩
  let W1 : Opens (Space (m+1)) := ⟨W0∩Z1,hW0.inter hZ1⟩
  have hχzero (z : Space (m+1)) (hz : z∈W0) : χ0 z=0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    exact Set.disjoint_left.mp hSep (subset_closure (hχO hs).2)
      (subset_closure (hW0P hz).2)
  have hηzero (z : Space (m+1)) (hz : z∈V0) : η0 z=0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    exact Set.disjoint_left.mp hSep (subset_closure (hV0O hz).2)
      (subset_closure (hηP hs).2)
  have hProduct (z : Space (m+1)) : χ0 z*η0 z=0 := by
    by_cases hz : z∈tsupport χ0
    · have hηz : η0 z=0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hs
        exact Set.disjoint_left.mp hSep (subset_closure (hχO hz).2)
          (subset_closure (hηP hs).2)
      rw [hηz,mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  have hV1χ : closure (V1 : Set (Space (m+1)))⊆tsupport χ0 := by
    apply closure_minimal
    · intro z hz
      apply subset_tsupport χ0
      change χ0 z≠0
      rw [hχone hz.1]
      exact one_ne_zero
    · exact isClosed_tsupport χ0
  have hW1η : closure (W1 : Set (Space (m+1)))⊆tsupport η0 := by
    apply closure_minimal
    · intro z hz
      apply subset_tsupport η0
      change η0 z≠0
      rw [hηone hz.1]
      exact one_ne_zero
    · exact isClosed_tsupport η0
  refine ⟨χ,η,ρ,ψ,V,W,Z,hZ,V1,W1,
    (fun z hz => hTD (hV0O hz).1),(fun z hz => hTD (hW0P hz).1),
    ?_,hχone,hχzero,hηzero,hηone,hProduct,hρRooms,hρone,hψZ,
    ⟨hxV (mem_singleton x),hKZ1 (Or.inl (mem_singleton x))⟩,
    (fun z hz => ⟨hyW hz,hKZ1 (Or.inr hz)⟩),
    inter_subset_left,inter_subset_left,
    (fun z hz => hψone hz.2),(fun z hz => hψone hz.2),
    hχc.of_isClosed_subset isClosed_closure hV1χ,
    hηc.of_isClosed_subset isClosed_closure hW1η,
    (fun z hz => (hχO (hV1χ hz)).1),(fun z hz => (hηP (hW1η hz)).1),
    ?_,(fun z => ⟨hχrange z,hηrange z,hρrange z,hψrange z⟩)⟩
  · rintro z (hz|hz)
    · exact (hV0O hz).1
    · exact (hW0P hz).1
  · exact hSep.mono
      (fun z hz => subset_closure (hχO (hV1χ hz)).2)
      (fun z hz => subset_closure (hηP (hW1η hz)).2)

end WeightedCalderon.PhysicalExterior
