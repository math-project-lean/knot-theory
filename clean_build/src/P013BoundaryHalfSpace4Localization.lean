import P013BoundaryHalfSpace4CompactJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Filter Function
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013HalfSpace4

def localizedMap (φ : E → ℝ) (f : E → E) : E → E := fun x => φ x • f x

theorem localizedMap_eqOn (φ : E → ℝ) (f : E → E) (U : Set E)
    (hφ : EqOn φ (fun _ => 1) U) : EqOn (localizedMap φ f) f U := by
  intro x hx
  simp only [localizedMap,hφ hx,one_smul]

theorem localizedMap_eventually_zero (φ : E → ℝ) (f : E → E) {p : E}
    (hp : p ∉ tsupport φ) : localizedMap φ f =ᶠ[𝓝 p] (fun _ => 0) := by
  have hopen : (tsupport φ)ᶜ ∈ 𝓝 p := isClosed_closure.isOpen_compl.mem_nhds hp
  filter_upwards [hopen] with y hy
  have hφy : φ y = 0 := by
    by_contra hh
    exact hy (subset_closure hh)
  simp only [localizedMap,hφy,zero_smul]

theorem localizedMap_hasCompactSupport (φ : E → ℝ) (f : E → E)
    (hφ : HasCompactSupport φ) : HasCompactSupport (localizedMap φ f) := by
  apply hφ.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx
  by_contra hh
  apply hx
  simp only [localizedMap,not_not.mp hh,zero_smul]

theorem localizedMap_relativeSupport_subset (φ : E → ℝ) (f : E → E) :
    relativeSupport (localizedMap φ f) ⊆ tsupport φ := by
  apply closure_minimal ?_ isClosed_closure
  intro x hx
  apply subset_closure
  by_contra hh
  apply hx.2
  simp only [localizedMap,not_not.mp hh,zero_smul]

theorem localizedMap_relativeSupport_compact (φ : E → ℝ) (f : E → E)
    (hφ : HasCompactSupport φ) : IsCompact (relativeSupport (localizedMap φ f)) :=
  hφ.of_isClosed_subset (relativeSupport_closed _) (localizedMap_relativeSupport_subset φ f)

theorem localizedMap_contDiffOn_halfspace (f : E → E) (V : Set E)
    (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f (V ∩ H)) (φ : E → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hSupport : tsupport φ ⊆ V) :
    ContDiffOn ℝ ∞ (localizedMap φ f) H := by
  intro p hpH
  by_cases hpV : p ∈ V
  · have hfLocal : ContDiffWithinAt ℝ ∞ f (H ∩ V) p := by
      simpa only [inter_comm] using hf p ⟨hpV,hpH⟩
    have hfH := (contDiffWithinAt_inter (hV.mem_nhds hpV)).mp hfLocal
    exact hφ.contDiffAt.contDiffWithinAt.smul hfH
  · have hpSupport : p ∉ tsupport φ := fun h => hpV (hSupport h)
    have hZero : localizedMap φ f =ᶠ[𝓝[H] p] (fun _ => 0) :=
      (localizedMap_eventually_zero φ f hpSupport).filter_mono nhdsWithin_le_nhds
    exact contDiffWithinAt_const.congr_of_eventuallyEq_of_mem hZero hpH

theorem exists_smooth_cutoff_near_point (V : Set E) (hV : IsOpen V) (x : E) (hx : x ∈ V) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ V ∧
      (∀ p, φ p ∈ Icc (0:ℝ) 1) ∧
      ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ EqOn φ (fun _ => 1) U := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx)
  let φ : ContDiffBump x :=
    { rIn := ε/4
      rOut := ε/2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hSupport : tsupport (φ : E → ℝ) ⊆ V := by
    rw [φ.tsupport_eq]
    intro p hp
    apply hBall
    change dist p x ≤ ε/2 at hp
    change dist p x < ε
    linarith
  refine ⟨φ,φ.contDiff,φ.hasCompactSupport,hSupport,fun p => ⟨φ.nonneg' p,φ.le_one⟩,
    Metric.ball x (ε/4),Metric.isOpen_ball,Metric.mem_ball_self (by positivity),?_,?_⟩
  · intro p hp
    apply hBall
    change dist p x < ε/4 at hp
    change dist p x < ε
    linarith
  · intro p hp
    exact φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hp)

theorem exists_localized_map (f : E → E) (V : Set E) (hV : IsOpen V)
    (x : E) (hx : x ∈ V ∩ H) (hf : ContDiffOn ℝ ∞ f (V ∩ H)) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ V ∧
      ContDiffOn ℝ ∞ (localizedMap φ f) H ∧ IsCompact (relativeSupport (localizedMap φ f)) ∧
      ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ EqOn (localizedMap φ f) f (U ∩ H) := by
  obtain ⟨φ,hφ,hcomp,hSupport,hbound,U,hU,hxU,hUV,hEq⟩ := exists_smooth_cutoff_near_point V hV x hx.1
  refine ⟨φ,hφ,hcomp,hSupport,localizedMap_contDiffOn_halfspace f V hV hf φ hφ hSupport,
    localizedMap_relativeSupport_compact φ f hcomp,U,hU,hxU,hUV,?_⟩
  exact (localizedMap_eqOn φ f U hEq).mono inter_subset_left

theorem exists_compact_halfspace_localization (f : E → E) (V : Set E) (hV : IsOpen V)
    (x : E) (hx : x ∈ V ∩ H) (hf : ContDiffOn ℝ ∞ f (V ∩ H)) :
    ∃ f₀ : E → E, ContDiffOn ℝ ∞ f₀ H ∧ HasCompactSupport f₀ ∧ IsCompact (relativeSupport f₀) ∧
      ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ EqOn f₀ f (U ∩ H) := by
  obtain ⟨φ,hφ,hcomp,hSupport,hs,hc,U,hU,hxU,hUV,hEq⟩ := exists_localized_map f V hV x hx hf
  exact ⟨localizedMap φ f,hs,localizedMap_hasCompactSupport φ f hcomp,hc,U,hU,hxU,hUV,hEq⟩

theorem jet_eqOn_of_eqOn_open {f₀ f : E → E} {U : Set E} (hU : IsOpen U)
    (hEq : EqOn f₀ f (U ∩ H)) (k : ℕ) : EqOn (jet f₀ k) (jet f k) (U ∩ H) := by
  intro p hp
  have hNeighborhood : U ∈ 𝓝[H] p := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hp.1)
  have hEqWithin : f₀ =ᶠ[𝓝[H] p] f := by
    filter_upwards [self_mem_nhdsWithin,hNeighborhood] with q hqH hq
    exact hEq ⟨hq,hqH⟩
  exact hEqWithin.iteratedFDerivWithin_eq (hEq hp) k

theorem exists_compact_halfspace_localization_with_jets (f : E → E) (V : Set E) (hV : IsOpen V)
    (x : E) (hx : x ∈ V ∩ H) (hf : ContDiffOn ℝ ∞ f (V ∩ H)) :
    ∃ f₀ : E → E, ContDiffOn ℝ ∞ f₀ H ∧ HasCompactSupport f₀ ∧ IsCompact (relativeSupport f₀) ∧
      (∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ H, ‖jet f₀ k p‖ ≤ M) ∧
      ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ EqOn f₀ f (U ∩ H) ∧
        ∀ k : ℕ, EqOn (jet f₀ k) (jet f k) (U ∩ H) := by
  obtain ⟨f₀,hs,hcomp,hc,U,hU,hxU,hUV,hEq⟩ := exists_compact_halfspace_localization f V hV x hx hf
  exact ⟨f₀,hs,hcomp,hc,exists_jet_bound hs hc,U,hU,hxU,hUV,hEq,
    jet_eqOn_of_eqOn_open hU hEq⟩

#print axioms exists_compact_halfspace_localization_with_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013HalfSpace4
