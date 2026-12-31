import KnotHolonomy.Dots.Development.FlatCorrespondence.DiscreteBundleTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelPathLift
import KnotHolonomy.Dots.Development.FlatCorrespondence.AdjointDiscreteTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.FaithfulParallelLift

/-!
# Intrinsic full-SU2 frame-cover round trip for a representation bundle

The cover uses exactly the already constructed representation transitions and
its actual local parallel frames, retaining the full group. Native covering
uniqueness identifies its monodromy with the existing principal transport.
Recovery at the specified original base frame proves literal rho, without
assuming a global trivialization of the representation-derived bundle.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology Filter Bundle unitInterval
open KnotHolonomy.Analysis.SU2BoundaryPlane
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2)

/-- The actual full discrete frame cover of the already constructed rho bundle.
Its transition functions are literally the same full-SU2 representation transitions. -/
def representationFrameCoverCore : FiberBundleCore ι X (DiscretePrimitiveFiber SU2) where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange i j x g := ⟨representationTransition C p ρ i j x * g.value⟩
  coordChange_self i x _ g := by
    apply DiscretePrimitiveFiber.ext
    change representationTransition C p ρ i i x * g.value = g.value
    rw [representationTransition_self, one_mul]
  coordChange_comp i j k x _ g := by
    apply DiscretePrimitiveFiber.ext
    change representationTransition C p ρ j k x * (representationTransition C p ρ i j x * g.value) = _
    rw [← mul_assoc, representationTransition_comp]
  continuousOn_coordChange i j := by
    let S := (C.baseSet i ∩ C.baseSet j) ×ˢ (univ : Set (DiscretePrimitiveFiber SU2))
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hp : Continuous (fun z : S => (⟨z.val.1, z.property.1⟩ : ↥(C.baseSet i ∩ C.baseSet j))) :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have ht : IsLocallyConstant (fun z : S => representationTransition C p ρ i j z.val.1) :=
      IsLocallyConstant.comp_continuous (X := S) (Y := ↥(C.baseSet i ∩ C.baseSet j))
        (Z := SU2) (g := fun x => representationTransition C p ρ i j x.val)
        (f := fun z => ⟨z.val.1, z.property.1⟩)
        (representationTransition_locallyConstant C p ρ i j) hp
    have hg : IsLocallyConstant (fun z : S => z.val.2) :=
      IsLocallyConstant.comp_continuous (X := S) (Y := DiscretePrimitiveFiber SU2)
        (Z := DiscretePrimitiveFiber SU2) (g := id) (f := fun z => z.val.2)
        (IsLocallyConstant.of_discrete _) (continuous_snd.comp continuous_subtype_val)
    exact ((ht.prodMk hg).comp (fun z : SU2 × DiscretePrimitiveFiber SU2 =>
      (⟨z.1 * z.2.value⟩ : DiscretePrimitiveFiber SU2))).continuous

/-- The true existing principal parallel lift read in the actual full discrete cover. -/
def representationFramePathCurve {a z : X} (γ : Path a z) (g : SU2) (t : I) :
    (representationFrameCoverCore C p ρ).TotalSpace :=
  ⟨γ t, ⟨show SU2 from (bundlePathLift C p ρ γ g t).snd⟩⟩

/-- Both actual frame bundles have precisely the same local full-group coordinate. -/
theorem representationFramePathCurve_chart {a z : X} (γ : Path a z) (g : SU2) (i : ι) (t : I) :
    ((representationFrameCoverCore C p ρ).localTriv i
      (representationFramePathCurve C p ρ γ g t)).2.value =
    ((representationBundleCore C p ρ).localTriv i (bundlePathLift C p ρ γ g t)).2 := rfl

/-- Actual local parallelism proves continuity in the intrinsic discrete-cover topology. -/
theorem representationFramePathCurve_continuous {a z : X} (γ : Path a z) (g : SU2) :
    Continuous (representationFramePathCurve C p ρ γ g) := by
  apply continuous_discreteCurve_of_local_germs (representationFrameCoverCore C p ρ)
  · exact γ.continuous
  · intro t i ht
    filter_upwards [bundlePathLift_locally_parallel C p ρ γ g t i ht] with s hs
    apply DiscretePrimitiveFiber.ext
    rw [representationFramePathCurve_chart, representationFramePathCurve_chart, hs]

/-- Native covering uniqueness identifies the constructed full lift with the genuine lift. -/
theorem representationFramePathCurve_eq_lift {a z : X} (γ : Path a z) (g : SU2) :
    representationFramePathCurve C p ρ γ g = discretePathLift (representationFrameCoverCore C p ρ) γ g := by
  apply discretePathLift_unique (representationFrameCoverCore C p ρ) γ g
  · exact representationFramePathCurve_continuous C p ρ γ g
  · intro t; rfl
  · have h0 : (show SU2 from (bundlePathLift C p ρ γ g 0).snd) = g :=
      congrArg (fun e : (representationBundleCore C p ρ).TotalSpace => (show SU2 from e.snd))
        (bundlePathLift_zero C p ρ γ g)
    change (⟨γ 0, ⟨show SU2 from (bundlePathLift C p ρ γ g 0).snd⟩⟩ :
      (representationFrameCoverCore C p ρ).TotalSpace) = ⟨a, ⟨g⟩⟩
    rw [h0]
    exact TotalSpace.ext γ.source (heq_of_eq rfl)

/-- Native full frame-cover monodromy is exactly the original principal transport. -/
theorem representationFrameMonodromy {a z : X} (γ : Path.Homotopic.Quotient a z) (g : SU2) :
    discreteMonodromyValue (representationFrameCoverCore C p ρ) γ g =
      representationTransport ρ (bundlePathFrame C p) γ * g := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [discreteMonodromyValue_path, ← representationFramePathCurve_eq_lift]
  change representationTransport ρ (bundlePathFrame C p)
    (Path.Homotopic.Quotient.mk (γ.subpath 0 1)) * g = _
  rw [Path.subpath_zero_one, Path.Homotopic.Quotient.mk_cast, representationTransport_cast]

/-- The full-SU2 round trip at the explicitly chosen original base frame is
literally rho, with neither an opposite representation nor an inverse. -/
theorem representationFrameHolonomy_roundTrip (γ : FundamentalGroup X b) :
    (show SU2 from representationBaseFrame C p ρ)⁻¹ *
      discreteMonodromyValue (representationFrameCoverCore C p ρ) γ
        (show SU2 from representationBaseFrame C p ρ) = ρ γ := by
  rw [representationFrameMonodromy]
  have hb := bundleCarry_loop_baseFrame C p ρ γ
  change representationTransport ρ (bundlePathFrame C p) γ *
      (show SU2 from representationBaseFrame C p ρ) =
    (show SU2 from representationBaseFrame C p ρ) * ρ γ at hb
  rw [hb, inv_mul_cancel_left]

/-- The actual discrete full-frame lift induces exactly the existing faithful
associated lift, including its unchanged native bundle carrier. -/
theorem representationFramePathLift_fundamental {a z : X} (γ : Path a z) (g : SU2)
    (v : FundamentalFiber) (t : I) :
    (⟨γ t, fundamentalAction
      (discreteBundleValue (representationFrameCoverCore C p ρ)
        (discretePathLift (representationFrameCoverCore C p ρ) γ g t)) v⟩ :
      (fundamentalBundleCore C p ρ).TotalSpace) = fundamentalPathLift C p ρ γ g v t := by
  rw [← representationFramePathCurve_eq_lift]
  rfl

section NativeCompatibility
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H X]
  (J : ModelWithCorners ℝ E H) [IsManifold J ∞ X]
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- The intrinsic frame-cover lift is analytically compatible with the actual
rho-derived faithful native connection: its columns have genuine smooth local
parallel extensions. This supplies the connection side of the full-group round trip. -/
theorem representationFramePathLift_native_parallel_extension {a z : X}
    (γ : Path a z) (g : SU2) (v : FundamentalFiber) (t : I) (i : ι)
    (ht : γ t ∈ C.baseSet i) :
    ∃ sectionField : (x : X) → (fundamentalBundleCore C p ρ).Fiber x,
      (∀ x ∈ C.baseSet i,
        ContMDiffAt J (J.prod 𝓘(ℝ, FundamentalFiber)) ∞
          (fun y => (⟨y, sectionField y⟩ : (fundamentalBundleCore C p ρ).TotalSpace)) x ∧
        fundamentalBundleConnection C p ρ J sectionField x = 0) ∧
      ∀ᶠ s in 𝓝 t,
        (⟨γ s, fundamentalAction
          (discreteBundleValue (representationFrameCoverCore C p ρ)
            (discretePathLift (representationFrameCoverCore C p ρ) γ g s)) v⟩ :
          (fundamentalBundleCore C p ρ).TotalSpace) =
        (⟨γ s, sectionField (γ s)⟩ : (fundamentalBundleCore C p ρ).TotalSpace) := by
  simpa only [representationFramePathLift_fundamental] using
    fundamentalPathLift_native_parallel_extension C p ρ J γ g v t i ht

end NativeCompatibility

end KnotHolonomy.Dots.Development.FlatCorrespondence
