import KnotHolonomy.ContractRevision20261028.CanonicalReferenceStage03Bundle
import KnotHolonomy.ContractRevision20261029.ActualNormalResidueAlgebra

/-!
The original smooth normal projection acts smoothly on actual ambient sections,
and the original parallel-reduction equation is differentiated through the
literal native Cartan curvature. All points stay in the given original
reduction neighborhood. No global bundle splitting or assigned curvature is
introduced. This is a local differential step toward physical transgression,
not its noncompact integration or regularization construction.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedProjectionRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionRegularity
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood

namespace KnotHolonomy.ContractRevision20261029.ActualParallelReductionCurvature
universe u
variable {K : Representative} {d : ImmersedDisk K}
    (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)

local instance actualNeighborhoodModelProductTopology :
    TopologicalSpace (R.neighborhood × SU2Model) :=
  @instTopologicalSpaceProd R.neighborhood SU2Model inferInstance inferInstance

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

local instance actualAmbientHomTopology :
    letI := G.ambientCharts; letI := G.ambientManifold
    TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
      (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) SU2Model E.AmbientFiber

/-- The existing zero extension is differentiated only inside its own original
open neighborhood, where the actual smooth projection proves regularity. -/
theorem projectedSection_smoothOn
    (s : (x : Ambient d) → E.AmbientFiber x) (hs : SmoothAmbientSection E s) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (TotalSpace.mk' SU2Model x (projectedSection E R s x) :
        TotalSpace SU2Model E.AmbientFiber)) R.neighborhood := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro x hx
  let q : R.neighborhood := ⟨x, hx⟩
  let e := trivializationAt SU2Model E.AmbientFiber x
  have hxe : x ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.AmbientFiber x
  let U : Set R.neighborhood := {p | p.val ∈ e.baseSet}
  let f : R.neighborhood → TotalSpace SU2Model E.AmbientFiber :=
    fun p => ⟨p.val, R.projection p (s p.val)⟩
  have hsmap : MapsTo (fun y => (TotalSpace.mk' SU2Model y (s y) :
      TotalSpace SU2Model E.AmbientFiber)) e.baseSet e.source := by
    intro y hy
    exact e.mem_source.mpr hy
  have hsc := ((e.contMDiffOn_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞) hsmap).mp
    (hs.contMDiffOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun y => (TotalSpace.mk' SU2Model y (s y) : TotalSpace SU2Model E.AmbientFiber))
      e.baseSet)).2
  have hc : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun p : R.neighborhood => (e ⟨p.val, s p.val⟩).2) U :=
    hsc.comp (contMDiff_subtype_val.contMDiffOn) (fun p hp => hp)
  have hmodel := (actualGenericProjectionModel_smoothOn G E R e).comp
    (contMDiffOn_id.prodMk hc) (fun p hp => hp)
  have hfmap : MapsTo f U e.source := by
    intro p hp
    exact e.mem_source.mpr hp
  have hf : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ f U := by
    apply (e.contMDiffOn_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞) hfmap).mpr
    refine ⟨contMDiff_subtype_val.contMDiffOn, ?_⟩
    apply hmodel.congr
    intro p hp
    dsimp only [Function.comp_def, actualGenericProjectionModel, f, id]
    rw [e.symmL_apply hp]
    rw [e.symm_apply_apply_mk hp]
  have hU : IsOpen U := e.open_baseSet.preimage continuous_subtype_val
  have hfq := hf.contMDiffAt (hU.mem_nhds (show q ∈ U from hxe))
  have heq : (fun p : R.neighborhood =>
      (TotalSpace.mk' SU2Model p.val (projectedSection E R s p.val) :
        TotalSpace SU2Model E.AmbientFiber)) = f := by
    funext p
    simp only [projectedSection, dif_pos p.property, f]
  rw [← heq] at hfq
  exact ((contMDiffAt_subtype_iff (I := 𝓡 4)
    (I' := (𝓡 4).prod 𝓘(ℝ, SU2Model)) (U := R.neighborhood) (x := q)
    (f := fun y : Ambient d => (TotalSpace.mk' SU2Model y
      (projectedSection E R s y) : TotalSpace SU2Model E.AmbientFiber))).mp hfq).contMDiffWithinAt

/-- Smoothness of a genuine derivative follows from the original native
connection law, not from an independently supplied differentiated section. -/
theorem covariantSection_smooth
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (s : (x : Ambient d) → E.AmbientFiber x) (hs : SmoothAmbientSection E s)
    (X : letI := G.ambientCharts; (x : Ambient d) → TangentSpace (𝓡 4) x)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X)) :
    SmoothAmbientSection E (fun x => B s x (X x)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  have hD := actualNativeLocalSectionDerivative_smooth E.bundle B hB
    Set.univ isOpen_univ s hs.contMDiffOn
  exact contMDiffOn_univ.mp (hD.clm_bundle_apply hX.contMDiffOn)

/-- Differentiate the SAME original parallel-projection equation once more
at an interior neighborhood point. Local smoothness was derived above. -/
theorem iterated_covariant_projection
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hP : ParallelReduction E R B)
    (s : (x : Ambient d) → E.AmbientFiber x) (hs : SmoothAmbientSection E s)
    (X Y : letI := G.ambientCharts; (x : Ambient d) → TangentSpace (𝓡 4) x)
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (q : R.neighborhood) :
    B (fun y => B (projectedSection E R s) y (Y y)) q.val (X q.val) =
      R.projection q (B (fun y => B s y (Y y)) q.val (X q.val)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  have hsY := covariantSection_smooth G E B hB s hs Y hY
  have hPs := projectedSection_smoothOn G E R s hs
  have hPD := actualNativeLocalSectionDerivative_smooth E.bundle B hB
    R.neighborhood R.neighborhood.isOpen (projectedSection E R s) hPs
  have hPY := hPD.clm_bundle_apply hY.contMDiffOn
  have hPds := projectedSection_smoothOn G E R (fun y => B s y (Y y)) hsY
  have he : ∀ᶠ y in 𝓝 q.val, B (projectedSection E R s) y (Y y) =
      projectedSection E R (fun z => B s z (Y z)) y := by
    filter_upwards [R.neighborhood.isOpen.mem_nhds q.property] with y hy
    unfold projectedSection
    split_ifs with hy'
    · exact hP s hs ⟨y, hy'⟩ (Y y)
    · exact (hy' hy).elim
  have hd := B.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hPY.contMDiffAt (R.neighborhood.isOpen.mem_nhds q.property)).mdifferentiableAt (by simp))
    ((hPds.contMDiffAt (R.neighborhood.isOpen.mem_nhds q.property)).mdifferentiableAt (by simp))
    Filter.univ_mem he
  exact (congrArg (fun L => L (X q.val)) hd).trans (hP _ hsY q (X q.val))

/-- The actual native Cartan curvature preserves the actual normal projection.
The full Lie-bracket term is retained; no commuting coordinate frame or
prescribed curvature tensor is assumed. -/
theorem ambientCurvatureAction_projected
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hP : ParallelReduction E R B)
    (s : (x : Ambient d) → E.AmbientFiber x) (hs : SmoothAmbientSection E s)
    (X Y : letI := G.ambientCharts; (x : Ambient d) → TangentSpace (𝓡 4) x)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (q : R.neighborhood) :
    ambientCurvatureAction E B X Y (projectedSection E R s) q.val =
      R.projection q (ambientCurvatureAction E B X Y s q.val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  unfold ambientCurvatureAction
  rw [iterated_covariant_projection G E R B hB hP s hs X Y hY q,
    iterated_covariant_projection G E R B hB hP s hs Y X hX q,
    hP s hs q]
  simp only [map_sub]

#print axioms projectedSection_smoothOn
#print axioms ambientCurvatureAction_projected
end KnotHolonomy.ContractRevision20261029.ActualParallelReductionCurvature
end
