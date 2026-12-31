import KnotHolonomy.Dots.Development.FlatCorrespondence.CocycleAffineTransport

/-! Native covering monodromy of the actually constructed cocycle correction cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance cocycleCoverSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable {M : Type} [TopologicalSpace M] [LocallyPathConnectedSpace M]
  {ι : Type*} {b : M} (C : SimplyConnectedOpenCover M ι)
  (p : (x : M) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup M b →* SU2) (c : groupCohomology.cocycles₁ (adjointRep ρ))
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
  (σ : ContMDiffSection I (su2 × ℝ) ∞ (cocycleExtensionBundleCore C p ρ c).Fiber)
  (hσ : ∀ x, (σ x).2 = 1)

/-- Actual path curve in the existing native primitive correction cover. -/
def cocyclePrimitivePathCurve {a z : M} (γ : Path a z) (v : su2) (t : unitInterval) :
    (adjointPrimitiveCore C p ρ (cocycleLocalPrimitive C p ρ c I σ) (cocycleLocalPrimitive_shift_locallyConstant C p ρ c I σ hσ)).TotalSpace :=
  ⟨γ t, ⟨cocycleAffineTransport C p ρ c (Path.Homotopic.Quotient.mk (γ.subpath 0 t)) v⟩⟩

/-- Its actual native chart coordinate is the literal affine action of the
same path-frame loop, on the true local chart domain. -/
theorem cocyclePrimitivePathCurve_chart {a z : M} (γ : Path a z) (v : su2)
    (t : unitInterval) (i : ι) (ht : γ t ∈ C.baseSet i) :
    (((adjointPrimitiveCore C p ρ (cocycleLocalPrimitive C p ρ c I σ) (cocycleLocalPrimitive_shift_locallyConstant C p ρ c I σ hσ)).localTriv i (cocyclePrimitivePathCurve C p ρ c I σ hσ γ v t)).2).value =
    cocycleAffineAction ρ c
      (frameChangeLoop (bundlePathFrame C p (γ t)) (localFrameAt p (C.simplyConnected i) (γ t)))
      (cocycleAffineTransport C p ρ c (Path.Homotopic.Quotient.mk (γ.subpath 0 t)) v) := by
  change ((adjointPrimitiveCore C p ρ (cocycleLocalPrimitive C p ρ c I σ) (cocycleLocalPrimitive_shift_locallyConstant C p ρ c I σ hσ)).coordChange (C.indexAt (γ t)) i (γ t)
    ⟨cocycleAffineTransport C p ρ c (Path.Homotopic.Quotient.mk (γ.subpath 0 t)) v⟩).value = _
  rw [cocyclePrimitiveCover_coordChange C p ρ c I σ hσ (C.indexAt (γ t)) i
    ⟨C.mem_baseSet_at (γ t), ht⟩]
  rfl

/-- Genuine native subpaths and the proved group-cocycle law make the actual
local correction-cover coordinate constant near every path parameter. -/
theorem cocyclePrimitivePathCurve_local_germ {a z : M} (γ : Path a z) (v : su2)
    (t : unitInterval) (i : ι) (ht : γ t ∈ C.baseSet i) :
    ∀ᶠ s in 𝓝 t,
      ((adjointPrimitiveCore C p ρ (cocycleLocalPrimitive C p ρ c I σ) (cocycleLocalPrimitive_shift_locallyConstant C p ρ c I σ hσ)).localTriv i (cocyclePrimitivePathCurve C p ρ c I σ hσ γ v s)).2 =
      ((adjointPrimitiveCore C p ρ (cocycleLocalPrimitive C p ρ c I σ) (cocycleLocalPrimitive_shift_locallyConstant C p ρ c I σ hσ)).localTriv i (cocyclePrimitivePathCurve C p ρ c I σ hσ γ v t)).2 := by
  filter_upwards [eventually_subpath_mem γ (C.isOpen_baseSet i) t ht] with s hs
  have hgs : γ s ∈ C.baseSet i := by simpa using hs 1
  apply DiscretePrimitiveFiber.ext
  rw [cocyclePrimitivePathCurve_chart C p ρ c I σ hσ γ v s i hgs,
    cocyclePrimitivePathCurve_chart C p ρ c I σ hσ γ v t i ht]
  unfold cocycleAffineTransport
  rw [← cocycleAffineAction_mul, ← cocycleAffineAction_mul]
  apply congrArg (fun g => cocycleAffineAction ρ c g v)
  have hl := frameChangeLoop_transport_path C p i ht hgs (γ.subpath t s) hs
  have hc := basedLoop_trans (bundlePathFrame C p)
    (Path.Homotopic.Quotient.mk (γ.subpath 0 t)) (Path.Homotopic.Quotient.mk (γ.subpath t s))
  rw [Path.Homotopic.mk_subpath_trans_mk_subpath γ 0 t s] at hc
  rw [hc, ← mul_assoc, hl]

/-- The constructed path curve is continuous in the actual native discrete
covering topology, by the derived local coordinate germs. -/
theorem cocyclePrimitivePathCurve_continuous {a z : M} (γ : Path a z) (v : su2) :
    Continuous (cocyclePrimitivePathCurve C p ρ c I σ hσ γ v) := by
  apply continuous_discreteCurve_of_local_germs (adjointPrimitiveCore C p ρ (cocycleLocalPrimitive C p ρ c I σ) (cocycleLocalPrimitive_shift_locallyConstant C p ρ c I σ hσ))
  · exact γ.continuous
  · intro t i ht
    exact cocyclePrimitivePathCurve_local_germ C p ρ c I σ hσ γ v t i ht

/-- Actual covering uniqueness identifies the constructed affine curve with the
native path lift. No transport or descent certificate is assumed. -/
theorem cocyclePrimitivePathCurve_eq_lift {a z : M} (γ : Path a z) (v : su2) :
    cocyclePrimitivePathCurve C p ρ c I σ hσ γ v = discretePathLift (adjointPrimitiveCore C p ρ (cocycleLocalPrimitive C p ρ c I σ) (cocycleLocalPrimitive_shift_locallyConstant C p ρ c I σ hσ)) γ v := by
  apply discretePathLift_unique (adjointPrimitiveCore C p ρ (cocycleLocalPrimitive C p ρ c I σ) (cocycleLocalPrimitive_shift_locallyConstant C p ρ c I σ hσ)) γ v
  · exact cocyclePrimitivePathCurve_continuous C p ρ c I σ hσ γ v
  · intro t
    rfl
  · have h0 : cocycleAffineTransport C p ρ c (Path.Homotopic.Quotient.mk (γ.subpath 0 0)) v = v := by
      simp
    change (⟨γ 0, ⟨cocycleAffineTransport C p ρ c (Path.Homotopic.Quotient.mk (γ.subpath 0 0)) v⟩⟩ : (adjointPrimitiveCore C p ρ (cocycleLocalPrimitive C p ρ c I σ) (cocycleLocalPrimitive_shift_locallyConstant C p ρ c I σ hσ)).TotalSpace) = ⟨a, ⟨v⟩⟩
    rw [h0]
    exact TotalSpace.ext γ.source (heq_of_eq rfl)

/-- The genuine native primitive-cover monodromy is precisely the affine
transport of the supplied native group cocycle, on actual path homotopy classes. -/
theorem cocyclePrimitiveMonodromy {a z : M} (γ : Path.Homotopic.Quotient a z) (v : su2) :
    primitiveMonodromy C p ρ (cocycleLocalPrimitive C p ρ c I σ) (cocycleLocalPrimitive_shift_locallyConstant C p ρ c I σ hσ) γ v = cocycleAffineTransport C p ρ c γ v := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [primitiveMonodromy, discreteMonodromyValue_path,
    ← cocyclePrimitivePathCurve_eq_lift C p ρ c I σ hσ γ v]
  change cocycleAffineTransport C p ρ c (Path.Homotopic.Quotient.mk (γ.subpath 0 1)) v = _
  rw [Path.subpath_zero_one, Path.Homotopic.Quotient.mk_cast, cocycleAffineTransport_cast]

end KnotHolonomy.Dots.Development.FlatCorrespondence
