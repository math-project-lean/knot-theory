import KnotHolonomy.Dots.Development.FlatCorrespondence.RepresentationBundle

/-! The full representation bundle carries an actual continuous principal right
action, free and transitive on each fiber. No adjoint quotient is taken. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology Bundle
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  (ρ : FundamentalGroup X b →* G)

/-- The action does not move the actual basepoint. -/
@[simp] theorem bundleRight_proj (e : (representationBundleCore C p ρ).TotalSpace) (g : G) :
    (bundleRight C p ρ e g).proj = e.proj := rfl

/-- Genuine freeness of the full group action. -/
theorem bundleRight_free (e : (representationBundleCore C p ρ).TotalSpace) {g h : G}
    (he : bundleRight C p ρ e g = bundleRight C p ρ e h) : g = h :=
  mul_left_cancel (congrArg (fun z : (representationBundleCore C p ρ).TotalSpace =>
    (show G from z.snd)) he)

/-- Any two points over the same actual basepoint differ by the actual right action. -/
theorem bundleRight_transitive (e f : (representationBundleCore C p ρ).TotalSpace)
    (hef : e.proj = f.proj) : ∃ g : G, bundleRight C p ρ e g = f := by
  rcases e with ⟨x, u⟩
  rcases f with ⟨y, v⟩
  change x = y at hef
  subst y
  refine ⟨(show G from u)⁻¹ * (show G from v), ?_⟩
  simp [bundleRight]

/-- Continuity is proved in the constructed total-space topology, using its actual charts. -/
theorem bundleRight_continuous :
    Continuous (fun z : (representationBundleCore C p ρ).TotalSpace × G =>
      bundleRight C p ρ z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [FiberBundle.continuousAt_totalSpace G]
  constructor
  · exact ((representationBundleCore C p ρ).continuous_proj.comp continuous_fst).continuousAt
  · change ContinuousAt
      (fun w : (representationBundleCore C p ρ).TotalSpace × G =>
        ((representationBundleCore C p ρ).localTriv (C.indexAt z.1.proj)
          (bundleRight C p ρ w.1 w.2)).2) z
    simp_rw [representationBundle_localTriv_right]
    have he : ContinuousAt
        ((representationBundleCore C p ρ).localTriv (C.indexAt z.1.proj)) z.1 :=
      ((representationBundleCore C p ρ).localTriv (C.indexAt z.1.proj)).continuousOn.continuousAt
        (((representationBundleCore C p ρ).localTriv (C.indexAt z.1.proj)).open_source.mem_nhds
          (by exact C.mem_baseSet_at z.1.proj))
    exact (he.comp continuous_fst.continuousAt).snd.mul continuous_snd.continuousAt

end KnotHolonomy.Dots.Development.FlatCorrespondence
