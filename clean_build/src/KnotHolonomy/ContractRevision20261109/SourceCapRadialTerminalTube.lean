import KnotHolonomy.ContractRevision20261109.SourceActualCapMembraneCycle

/-!
For ANY actual open set containing the whole same cap axis, all original
radial sheets enter it on ONE common terminal interval. Compactness is
used on the original cap, finiteness on the original slit fibre. The
choice precedes every sheet, cap point and loop. No neighborhood supplied
here is falsely asserted to retract onto the whole curtain.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
namespace KnotHolonomy.ContractRevision20261109.SourceCapRadialTerminalTube

theorem compact_family_terminal_eventually {A X : Type*}
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace X]
    (F : C(A × unitInterval,X)) (V : Set X) (hV : IsOpen V)
    (haxis : ∀ p, F (p,1)∈V) :
    ∀ᶠ t in 𝓝 (1:unitInterval), ∀ p, F (p,t)∈V := by
  have hp : (univ : Set A) ×ˢ {(1:unitInterval)} ⊆ F ⁻¹' V := by
    rintro ⟨p,t⟩ ⟨_,ht⟩
    have ht' : t=1 := ht
    rw [ht']
    exact haxis p
  obtain ⟨U,W,_,hW,hU,h1,hUW⟩ := generalized_tube_lemma
    isCompact_univ isCompact_singleton (hV.preimage F.continuous) hp
  filter_upwards [hW.mem_nhds (h1 (mem_singleton (1:unitInterval)))] with t ht p
  exact hUW ⟨hU (mem_univ p),ht⟩

theorem terminal_interval_of_eventually {P : unitInterval → Prop}
    (h : ∀ᶠ t in 𝓝 (1:unitInterval),P t) :
    ∃ a : unitInterval, 0<a.val ∧ a.val<1 ∧ ∀ t : unitInterval, a≤t → P t := by
  obtain ⟨epsilon,he,hball⟩ := Metric.mem_nhds_iff.mp h
  have hm : 0<min epsilon 1 := lt_min he zero_lt_one
  have hm1 : min epsilon 1≤1 := min_le_right _ _
  let a : unitInterval := ⟨1-min epsilon 1/2,by constructor <;> linarith⟩
  have ha : a.val=1-min epsilon 1/2 := rfl
  refine ⟨a,by rw [ha];linarith,by rw [ha];linarith,?_⟩
  intro t ht
  apply hball
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
  change |t.val-1|<epsilon
  rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)]
  have ht' : a.val≤t.val := ht
  rw [ha] at ht'
  linarith [min_le_left epsilon 1]

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitSheets SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapRadialFilledExtension
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem actual_radial_common_terminal_interval (n : ℕ) (hn : 0<n)
    (V : Set (CapFilledCarrier x d n)) (hV : IsOpen V)
    (haxis : ∀ p,capBranchInclusion x d n p∈V) :
    ∃ a : unitInterval,0<a.val ∧ a.val<1 ∧
      ∀ (e : CapSlitCoverFiber x d n) (p : CapSurface x) (t : unitInterval),
        a≤t → capRadialFilledMap x d n hn e (p,t)∈V := by
  letI : Finite (CapSlitCoverFiber x d n) := capSlitSheet_index_finite x d n hn
  have he (e : CapSlitCoverFiber x d n) :
      ∀ᶠ t in 𝓝 (1:unitInterval),∀ p,capRadialFilledMap x d n hn e (p,t)∈V :=
    compact_family_terminal_eventually (capRadialFilledMap x d n hn e) V hV
      (fun p => by rw [capRadialFilledMap_axis];exact haxis p)
  have hcommon : ∀ᶠ t in 𝓝 (1:unitInterval),
      ∀ (e : CapSlitCoverFiber x d n) p,capRadialFilledMap x d n hn e (p,t)∈V :=
    Filter.eventually_all.mpr he
  obtain ⟨a,ha,ha1,haV⟩ := terminal_interval_of_eventually hcommon
  exact ⟨a,ha,ha1,fun e p t ht => haV t ht e p⟩

#print axioms actual_radial_common_terminal_interval
end KnotHolonomy.ContractRevision20261109.SourceCapRadialTerminalTube
