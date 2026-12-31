import KnotHolonomy.Dots.Development.FlatCorrespondence.PrincipalAction

/-!
# Full-group transport on the constructed bundle

The fiber coordinate uses the distinguished local path frame that actually
specified the bundle topology. Transport is constant in every actual local chart
along paths contained in that chart. A supplied explicit basepoint framing
recovers the original representation, including all central data.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology Bundle
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  (ρ : FundamentalGroup X b →* G)

/-- The actual distinguished local path frame used for the native bundle carrier. -/
def bundlePathFrame (x : X) : Path.Homotopic.Quotient b x :=
  localFrameAt p (C.simplyConnected (C.indexAt x)) x

/-- Full-group transport between the actual native fibers. -/
def bundleCarry {x y : X} (γ : Path.Homotopic.Quotient x y)
    (u : (representationBundleCore C p ρ).Fiber x) : (representationBundleCore C p ρ).Fiber y :=
  representationTransport ρ (bundlePathFrame C p) γ * (show G from u)

@[simp] theorem bundleCarry_refl (x : X) (u : (representationBundleCore C p ρ).Fiber x) :
    bundleCarry C p ρ (Path.Homotopic.Quotient.refl x) u = u := by
  simp [bundleCarry]

theorem bundleCarry_trans {x y z : X} (γ : Path.Homotopic.Quotient x y)
    (η : Path.Homotopic.Quotient y z) (u : (representationBundleCore C p ρ).Fiber x) :
    bundleCarry C p ρ η (bundleCarry C p ρ γ u) = bundleCarry C p ρ (γ.trans η) u := by
  simp [bundleCarry, representationTransport_trans, mul_assoc]

/-- Actual local path homotopy uniqueness forces trivial transport in its local frame. -/
theorem localFrame_transport_path (i : ι) {x y : X} (hx : x ∈ C.baseSet i)
    (hy : y ∈ C.baseSet i) (γ : Path x y) (hγ : ∀ t, γ t ∈ C.baseSet i) :
    representationTransport ρ (localFrameAt p (C.simplyConnected i)) ⟦γ⟧ = 1 := by
  have hh : localFrameAt p (C.simplyConnected i) y =
      (localFrameAt p (C.simplyConnected i) x).trans ⟦γ⟧ := by
    rw [localFrameAt_of_mem p _ hy, localFrameAt_of_mem p _ hx]
    exact localPathFrame_append p _ hx hy γ hγ
  unfold representationTransport basedLoop
  rw [← hh, Path.Homotopic.Quotient.trans_symm]
  exact map_one ρ

/-- Exact compatibility of full transport with the actual bundle transition functions. -/
theorem bundleTransport_local_frame (i : ι) {x y : X} (hx : x ∈ C.baseSet i)
    (hy : y ∈ C.baseSet i) (γ : Path x y) (hγ : ∀ t, γ t ∈ C.baseSet i) :
    representationTransition C p ρ (C.indexAt y) i y *
      representationTransport ρ (bundlePathFrame C p) ⟦γ⟧ =
    representationTransition C p ρ (C.indexAt x) i x := by
  have h := representationTransport_change_frames ρ (bundlePathFrame C p)
    (localFrameAt p (C.simplyConnected i)) (Path.Homotopic.Quotient.mk γ)
  have hl : representationTransport ρ (localFrameAt p (C.simplyConnected i))
      (Path.Homotopic.Quotient.mk γ) = 1 := localFrame_transport_path C p ρ i hx hy γ hγ
  rw [hl, one_mul] at h
  exact h

/-- An actual path contained in a local patch preserves its actual local fiber coordinate. -/
theorem bundleCarry_localTriv (i : ι) {x y : X} (hx : x ∈ C.baseSet i)
    (hy : y ∈ C.baseSet i) (γ : Path x y) (hγ : ∀ t, γ t ∈ C.baseSet i)
    (u : (representationBundleCore C p ρ).Fiber x) :
    ((representationBundleCore C p ρ).localTriv i
      (⟨y, bundleCarry C p ρ ⟦γ⟧ u⟩ : (representationBundleCore C p ρ).TotalSpace)).2 =
    ((representationBundleCore C p ρ).localTriv i
      (⟨x, u⟩ : (representationBundleCore C p ρ).TotalSpace)).2 := by
  change representationTransition C p ρ (C.indexAt y) i y *
      (representationTransport ρ (bundlePathFrame C p) ⟦γ⟧ * (show G from u)) =
    representationTransition C p ρ (C.indexAt x) i x * (show G from u)
  rw [← mul_assoc, bundleTransport_local_frame C p ρ i hx hy γ hγ]

/-- The explicit fiber coordinate corresponding to the original representation framing. -/
def representationBaseFrame : (representationBundleCore C p ρ).Fiber b :=
  show G from (ρ (bundlePathFrame C p b))⁻¹

/-- Literal recovery of the original based representation at the actual specified fiber point.
This does not pass through the adjoint action, and therefore retains central SU2 holonomy. -/
theorem bundleCarry_loop_baseFrame (γ : FundamentalGroup X b) :
    bundleCarry C p ρ γ (representationBaseFrame C p ρ) =
      (show G from representationBaseFrame C p ρ) * ρ γ := by
  let q : FundamentalGroup X b := bundlePathFrame C p b
  have hq : basedLoop (bundlePathFrame C p) γ = q⁻¹ * γ * q :=
    Path.Homotopic.Quotient.trans_assoc q γ q.symm
  change ρ (basedLoop (bundlePathFrame C p) γ) * (ρ q)⁻¹ = (ρ q)⁻¹ * ρ γ
  rw [hq, map_mul, map_mul, map_inv]
  group

end KnotHolonomy.Dots.Development.FlatCorrespondence
