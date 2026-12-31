import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open PhysicalTangentMetric PhysicalTangent

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTransportedPhysicalFramesPreserveTheActualKappaDensity

universe u

open private positiveMetricBasis from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private kappa_in_physical_frame smooth_kappa_agrees from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy

private def unitAxis (i : Fin 4) : Model 4 :=
  EuclideanSpace.single i (1 : ℝ)

private def frameVectors (e : Model 4 ≃L[ℝ] Model 4) (i : Fin 4) : Model 4 :=
  e (unitAxis i)

private def positiveFrame
    {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G) (e : Model 4 ≃L[ℝ] Model 4) : Prop :=
  (∀ i j : Fin 4,
    @SmoothMetric.tensor 4 (ASDGeometry.Complement G) _
      (ASDGeometry.complementCharts G) g q (frameVectors e i) (frameVectors e j) =
        if i = j then 1 else 0) ∧
  0 < ASDGeometry.orientationForm G q (frameVectors e)

-- A frame is chosen at just one point. No regularity of the choices is used.
private theorem choose_positive_frame
    {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G) :
    ∃ e : Model 4 ≃L[ℝ] Model 4, positiveFrame G g q e := by
  classical
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let b := (positiveMetricBasis G g q).val
  let e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q :=
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv
      (b.toBasis.map (toNative g q)) (Equiv.refl (Fin 4))).toContinuousLinearEquiv
  let v := fun i : Fin 4 => toNative g q (b i)
  have he (i : Fin 4) : e (EuclideanSpace.single i (1 : ℝ)) = v i := by
    rw [← EuclideanSpace.basisFun_apply]
    change ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv
      (b.toBasis.map (toNative g q)) (Equiv.refl (Fin 4)))
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i) = _
    rw [Basis.equiv_apply]
    rfl
  refine ⟨e, ?_, ?_⟩
  · intro i j
    change g.tensor q (e (EuclideanSpace.single i (1 : ℝ)))
      (e (EuclideanSpace.single j (1 : ℝ))) = _
    rw [he, he]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  · change 0 < ASDGeometry.orientationForm G q
      (fun i => e (EuclideanSpace.single i (1 : ℝ)))
    simp only [he]
    exact (positiveMetricBasis G g q).property

private theorem transport_positive_frame
    {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G')
    (q : ASDGeometry.Complement G')
    (D e : Model 4 ≃L[ℝ] Model 4)
    (ho : ∀ v : Fin 4 → Model 4,
      ASDGeometry.orientationForm G' q v =
        ASDGeometry.orientationForm G q (fun i => D (v i)))
    (hg : ∀ v w : Model 4,
      @SmoothMetric.tensor 4 (ASDGeometry.Complement G') _
        (ASDGeometry.complementCharts G') g' q v w =
      @SmoothMetric.tensor 4 (ASDGeometry.Complement G) _
        (ASDGeometry.complementCharts G) g q (D v) (D w))
    (he : positiveFrame G' g' q e) :
    positiveFrame G g q (e.trans D) := by
  constructor
  · intro i j
    exact (hg (frameVectors e i) (frameVectors e j)).symm.trans (he.1 i j)
  · exact lt_of_lt_of_eq he.2 (ho (frameVectors e))

-- The fiber dimension comes from the actual bundle trivialization.
-- This avoids choosing a global frame on either complement.
private theorem fiber_dimension
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (q : ASDGeometry.Complement G) :
    Module.finrank ℂ (E.Fiber q) = 2 := by
  let f := VectorBundle.continuousLinearEquivAt ℂ SU2Model E.Fiber q
  have hd : Module.finrank ℂ (E.Fiber q) = Module.finrank ℂ SU2Model :=
    f.toLinearEquiv.finrank_eq
  simpa [SU2Model] using hd

private def fiberBasis
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (q : ASDGeometry.Complement G) :
    OrthonormalBasis (Fin 2) ℂ (E.Fiber q) := by
  classical
  exact (stdOrthonormalBasis ℂ (E.Fiber q)).reindex
    (finCongr (fiber_dimension E q))

-- The two positions in the matrix product are in opposite order.
private def traceSum (M : Fin 6 → Fin 2 → Fin 2 → ℂ) : ℝ :=
  ∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2,
    (M l i j * M (ASDGeometry.complementaryPair l) j i).re

private def curvEntry
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) (e : Model 4 ≃L[ℝ] Model 4)
    (o : OrthonormalBasis (Fin 2) ℂ (E.Fiber q))
    (l : Fin 6) (i j : Fin 2) : ℂ :=
  o.repr (ASDAdjoint.AdjointFiber.toEnd _
    (F q ![frameVectors e (ASDGeometry.pairFirst l),
           frameVectors e (ASDGeometry.pairSecond l)]) (o j)) i

private theorem configuration_in_frame
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (g : ASDGeometry.Metric G)
    (A : ASDConfiguration.SmoothSU2Connection E)
    (F : ASDClosedGraph.TwoForm E)
    (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F)
    (q : ASDGeometry.Complement G)
    (e : Model 4 ≃L[ℝ] Model 4)
    (o : OrthonormalBasis (Fin 2) ℂ (E.Fiber q))
    (he : positiveFrame G g q e) :
    ASDConfiguration.kappaDensity E g A q =
      traceSum (curvEntry E F q e o) / (8 * Real.pi ^ 2) := by
  calc
    ASDConfiguration.kappaDensity E g A q =
        ASDClosedGraph.curvatureKappaDensity E g F q :=
      (smooth_kappa_agrees E g A F hF q).symm
    _ = traceSum (curvEntry E F q e o) / (8 * Real.pi ^ 2) :=
      kappa_in_physical_frame E g F q e o he.1 he.2

private theorem mapped_basis_coeff
    {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (L : V ≃ₗᵢ[ℂ] W)
    (o : OrthonormalBasis (Fin 2) ℂ V)
    (T : V →L[ℂ] V) (U : W →L[ℂ] W)
    (h : ∀ z : V, L (T z) = U (L z))
    (i j : Fin 2) :
    o.repr (T (o j)) i =
      (o.map L).repr (U ((o.map L) j)) i := by
  change o.repr (T (o j)) i = o.repr (L.symm (U (L (o j)))) i
  rw [← h, L.symm_apply_apply]

private theorem entries_in_transported_frame
    {K : Representative} {d : ImmersedDisk K}
    {G G' : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (F : ASDClosedGraph.TwoForm E) (F' : ASDClosedGraph.TwoForm E')
    (q : ASDGeometry.Complement G')
    (D : Model 4 ≃L[ℝ] Model 4)
    (L : E'.Fiber q ≃ₗᵢ[ℂ] E.Fiber q)
    (h : ∀ (v w : Model 4) (z : E'.Fiber q),
      L (ASDAdjoint.AdjointFiber.toEnd _ (F' q ![v,w]) z) =
        ASDAdjoint.AdjointFiber.toEnd _ (F q ![D v,D w]) (L z))
    (e : Model 4 ≃L[ℝ] Model 4)
    (o : OrthonormalBasis (Fin 2) ℂ (E'.Fiber q)) :
    curvEntry E' F' q e o =
      curvEntry E F q (e.trans D) (o.map L) := by
  funext l i j
  let v := frameVectors e (ASDGeometry.pairFirst l)
  let w := frameVectors e (ASDGeometry.pairSecond l)
  let T := ASDAdjoint.AdjointFiber.toEnd _ (F' q ![v,w])
  let U := ASDAdjoint.AdjointFiber.toEnd _ (F q ![D v,D w])
  exact mapped_basis_coeff L o T U (h v w) i j

private theorem matching_frame_values
    {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G')
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (A : ASDConfiguration.SmoothSU2Connection E)
    (A' : ASDConfiguration.SmoothSU2Connection E')
    (F : ASDClosedGraph.TwoForm E) (F' : ASDClosedGraph.TwoForm E')
    (q : ASDGeometry.Complement G')
    (D : Model 4 ≃L[ℝ] Model 4)
    (L : E'.Fiber q ≃ₗᵢ[ℂ] E.Fiber q)
    (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F)
    (hF' : ASDClosedGraph.CurvatureRepresents E' A'.val.val F')
    (h : ∀ (v w : Model 4) (z : E'.Fiber q),
      L (ASDAdjoint.AdjointFiber.toEnd _ (F' q ![v,w]) z) =
        ASDAdjoint.AdjointFiber.toEnd _ (F q ![D v,D w]) (L z))
    (e : Model 4 ≃L[ℝ] Model 4)
    (o : OrthonormalBasis (Fin 2) ℂ (E'.Fiber q))
    (he' : positiveFrame G' g' q e)
    (he : positiveFrame G g q (e.trans D)) :
    let M := curvEntry E' F' q e o
    ASDConfiguration.kappaDensity E' g' A' q =
      traceSum M / (8 * Real.pi ^ 2) ∧
    ASDConfiguration.kappaDensity E g A q =
      traceSum M / (8 * Real.pi ^ 2) := by
  intro M
  let N := curvEntry E F q (e.trans D) (o.map L)
  have hMN : M = N :=
    entries_in_transported_frame E E' F F' q D L h e o
  refine ⟨configuration_in_frame E' g' A' F' hF' q e o he', ?_⟩
  calc
    ASDConfiguration.kappaDensity E g A q =
        traceSum N / (8 * Real.pi ^ 2) :=
      configuration_in_frame E g A F hF q (e.trans D) (o.map L) he
    _ = traceSum M / (8 * Real.pi ^ 2) :=
      congrArg (fun B => traceSum B / (8 * Real.pi ^ 2)) hMN.symm

-- For the integral application retain the actual representative. Neither
-- existence of an integral nor an almost-everywhere replacement is needed
-- for this comparison of functions.
private theorem representative_restricted_norms
    {P : Type} [MeasurableSpace P] (ν : Measure P)
    (c f : P → ℝ)
    (hc : c = f) (w : P → ℝ)
    (s : Set P) (p : ℝ≥0∞) :
    (MemLp (fun q => w q * c q) p (ν.restrict s) ↔
      MemLp (fun q => w q * f q) p (ν.restrict s)) ∧
    eLpNorm (fun q => w q * c q) p (ν.restrict s) =
      eLpNorm (fun q => w q * f q) p (ν.restrict s) := by
  have hfun : (fun q => w q * c q) = (fun q => w q * f q) :=
    congrArg (fun g : P → ℝ => fun q => w q * g q) hc
  rw [hfun]
  exact ⟨Iff.rfl, rfl⟩

private theorem represented_kappa_tests
    {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d}
    (g : ASDGeometry.Metric G) (E : FramedSU2Bundle.{u} d G)
    (A : ASDConfiguration.SmoothSU2Connection E)
    (F : ASDClosedGraph.TwoForm E)
    (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F) :
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    let c : P → ℝ := ASDClosedGraph.curvatureKappaDensity E g F
    let f : P → ℝ := ASDConfiguration.kappaDensity E g A
    c = f ∧
    ∀ ν : ASDGeometry.VolumeMeasure G,
      (Integrable c ν ↔ ASDConfiguration.KappaIntegrable E g ν A) ∧
      (∫ q, c q ∂ν) = ASDConfiguration.kappa E g ν A ∧
      (∀ w : P → ℝ,
        (Integrable (fun q => w q * c q) ν ↔
          Integrable (fun q => w q * f q) ν) ∧
        (∫ q, w q * c q ∂ν) = (∫ q, w q * f q ∂ν)) ∧
      (∀ (w : P → ℝ) (s : Set P) (p : ℝ≥0∞),
        (MemLp (fun q => w q * c q) p (ν.restrict s) ↔
          MemLp (fun q => w q * f q) p (ν.restrict s)) ∧
        eLpNorm (fun q => w q * c q) p (ν.restrict s) =
          eLpNorm (fun q => w q * f q) p (ν.restrict s)) := by
  intro P
  let _ : MeasurableSpace P := borel P
  intro c f
  have hc : c = f := by
    funext q
    exact smooth_kappa_agrees E g A F hF q
  refine ⟨hc, ?_⟩
  intro ν
  refine ⟨?_, ?_, ?_, representative_restricted_norms ν c f hc⟩
  · change Integrable c ν ↔ Integrable f ν
    rw [hc]
  · change (∫ q, c q ∂ν) = ∫ q, f q ∂ν
    rw [hc]
  · intro w
    rw [hc]
    exact ⟨Iff.rfl, rfl⟩

/-- The curvature actions need only intertwine in this single fiber.
The two complement charts enter independently through the two metrics. -/
theorem transported_physical_frames_preserve_the_actual_kappa_density :
  ∀ {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G')
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (A : ASDConfiguration.SmoothSU2Connection E)
    (A' : ASDConfiguration.SmoothSU2Connection E')
    (F : ASDClosedGraph.TwoForm E) (F' : ASDClosedGraph.TwoForm E')
    (q : ASDGeometry.Complement G')
    (D : Model 4 ≃L[ℝ] Model 4)
    (L : E'.Fiber q ≃ₗᵢ[ℂ] E.Fiber q),
    ASDClosedGraph.CurvatureRepresents E A.val.val F →
    ASDClosedGraph.CurvatureRepresents E' A'.val.val F' →
    (∀ v : Fin 4 → Model 4,
      ASDGeometry.orientationForm G' q v =
        ASDGeometry.orientationForm G q (fun i => D (v i))) →
    (∀ v w : Model 4,
      @SmoothMetric.tensor 4 (ASDGeometry.Complement G') _
        (ASDGeometry.complementCharts G') g' q v w =
      @SmoothMetric.tensor 4 (ASDGeometry.Complement G) _
        (ASDGeometry.complementCharts G) g q (D v) (D w)) →
    (∀ (v w : Model 4) (z : E'.Fiber q),
      L (ASDAdjoint.AdjointFiber.toEnd _ (F' q ![v,w]) z) =
        ASDAdjoint.AdjointFiber.toEnd _ (F q ![D v,D w]) (L z)) →
    ASDConfiguration.kappaDensity E' g' A' q =
      ASDConfiguration.kappaDensity E g A q := by
  intro K d G G' g g' E E' A A' F F' q D L hF hF' ho hg h
  obtain ⟨e, he'⟩ := choose_positive_frame G' g' q
  have he : positiveFrame G g q (e.trans D) :=
    transport_positive_frame G G' g g' q D e ho hg he'
  let o := fiberBasis E' q
  obtain ⟨hnew, hold⟩ :=
    matching_frame_values G G' g g' E E' A A' F F' q D L hF hF' h e o he' he
  exact hnew.trans hold.symm

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G')
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (A : ASDConfiguration.SmoothSU2Connection E)
    (A' : ASDConfiguration.SmoothSU2Connection E')
    (F : ASDClosedGraph.TwoForm E) (F' : ASDClosedGraph.TwoForm E')
    (q : ASDGeometry.Complement G')
    (D : Model 4 ≃L[ℝ] Model 4)
    (L : E'.Fiber q ≃ₗᵢ[ℂ] E.Fiber q),
    ASDClosedGraph.CurvatureRepresents E A.val.val F →
    ASDClosedGraph.CurvatureRepresents E' A'.val.val F' →
    (∀ v : Fin 4 → Model 4,
      ASDGeometry.orientationForm G' q v =
        ASDGeometry.orientationForm G q (fun i => D (v i))) →
    (∀ v w : Model 4,
      @SmoothMetric.tensor 4 (ASDGeometry.Complement G') _
        (ASDGeometry.complementCharts G') g' q v w =
      @SmoothMetric.tensor 4 (ASDGeometry.Complement G) _
        (ASDGeometry.complementCharts G) g q (D v) (D w)) →
    (∀ (v w : Model 4) (z : E'.Fiber q),
      L (ASDAdjoint.AdjointFiber.toEnd _ (F' q ![v,w]) z) =
        ASDAdjoint.AdjointFiber.toEnd _ (F q ![D v,D w]) (L z)) →
    ASDConfiguration.kappaDensity E' g' A' q =
      ASDConfiguration.kappaDensity E g A q := transported_physical_frames_preserve_the_actual_kappa_density.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASDTransportedPhysicalFramesPreserveTheActualKappaDensity
