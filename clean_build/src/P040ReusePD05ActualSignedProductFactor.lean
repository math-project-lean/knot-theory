-- Original retained source proof, rechecked on fixed V001; import paths and warning policy only adapted.
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualGC11FourPositiveCover
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open GC01 GC02 GC03 GC05 GC07 GC11
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualAuxiliaryDouble x d n hn
local notation "E" => RawDoubleCoords
local notation "sG" => actualDoubleGeneratorCalibration x d n hn

theorem actual_signed_product_factor
    [A : ChartedSpace RawDoubleCoords (ActualAuxiliaryDouble x d n hn)]
    [IsManifold 𝓘(ℝ,RawDoubleCoords) ∞ (ActualAuxiliaryDouble x d n hn)]
    [CompactSpace (ActualAuxiliaryDouble x d n hn)] [T2Space (ActualAuxiliaryDouble x d n hn)]
    (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (M) (E))
    (laws : ProducedGeneratorOrientationLaws x d n hn Gen A)
    (ind : (M) → ActualDoubleGenerator x d n hn) (indAt : ∀ p, Gen (ind p) = chartAt (E) p)
    (G : FibreTensor («M»:=(M)) 𝓘(ℝ,RawDoubleCoords)) (sm : ChartSmoothTensorOn 𝓘(ℝ,RawDoubleCoords) G univ)
    (sy : ∀ q u v, G q u v = G q v u) (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    (L : (E) ≃L[ℝ] Coord 4) (p : M)
    (P : ClosedNativePatch 𝓘(ℝ,RawDoubleCoords) G (ordinaryManifoldChart L p) p)
    (T : Set (M)) (sub : T ⊆ P.carrier) (q : M) (hq : q ∈ T)
    (st : StarConvex ℝ 0 (P.coord q '' T)) (R : (E) →L[ℝ] (E))
    (sg : ∀ y ∈ T, 0 < R.det * sG (ind p) (Gen (ind p) y)) :
    let a := fun y : M => signedNativePointChart (Gen (ind y)) (sG (ind y) (Gen (ind y) y)) (laws.2.1 _ _)
    ∃ c : OpenPartialHomeomorph (M) (E), T ⊆ c.source ∧ StarConvex ℝ 0 (c '' T) ∧
      ∀ y ∈ T, DifferentiableAt ℝ (actualRelativeChartOverlap c (a y)) (c y) ∧
        0 < (fderiv ℝ (actualRelativeChartOverlap c (a y)) (c y)).det := by
  dsimp only
  obtain ⟨Φ,Φsub,Φeq,Φstar,Φpos⟩ := typed_positive_chart G sm sy pos L p P T sub q hq st R _ sg
  let c := Φ.toOpenPartialHomeomorph
  refine ⟨c,Φsub,Φstar,?_⟩
  intro y hy
  have kp : y ∈ (Gen (ind y)).source := by rw [indAt y]; exact mem_chart_source _ _
  have bp : y ∈ (Gen (ind p)).source := by rw [indAt p]; exact (P.location (sub hy)).1.1
  let β := sG (ind y) (Gen (ind y) y)
  let K := actualPointOrientationCorrectionIso β (laws.2.1 _ _)
  let k := signedNativePointChart (Gen (ind y)) β (laws.2.1 _ _)
  have sk : ContMDiffOn 𝓘(ℝ,RawDoubleCoords) 𝓘(ℝ,RawDoubleCoords) ∞ k k.source := by
    apply K.contDiff.contMDiff.comp_contMDiffOn
    have h := contMDiffOn_chart (I:=𝓘(ℝ,RawDoubleCoords)) (n:=∞) (x:=y)
    rw [←indAt y] at h
    exact h.mono inter_subset_left
  have dk := smooth_actual_coordinate_overlap c k y (Φsub hy) ⟨kp,trivial⟩ Φ.contMDiffOn_invFun sk
  have di : DifferentiableAt ℝ (actualRelativeChartOverlap (Gen (ind p)) (Gen (ind y))) (Gen (ind p) y) := by
    rw [indAt p,indAt y]
    exact canonical_native_chart_overlap_differentiable p y y
      (by rw [←indAt p]; exact bp) (by rw [←indAt y]; exact kp)
  dsimp only at Φeq Φpos
  let f := fun u : E =>
    R (L.symm ((fderiv ℝ (fun v : Coord 4 =>
      (P.B.chart ((ordinaryManifoldChart L p).chart q,v)).2) 0)
      (normalLog P.B ((ordinaryManifoldChart L p).chart q) (L u))))
  have f0 : ∀ z, c z = f (Gen (ind p) z) := by
    intro z
    rw [indAt p]
    exact Φeq z
  have pf : 0 < (fderiv ℝ f (Gen (ind p) y)).det * sG (ind p) (Gen (ind p) y) := by
    simpa only [indAt p] using Φpos y hy
  have df : DifferentiableAt ℝ f (Gen (ind p) y) := by
    by_contra bad
    rw [fderiv_zero_of_not_differentiableAt bad] at pf
    simp [ContinuousLinearMap.det] at pf
  have kr : 0 < (fderiv ℝ K (Gen (ind y) y)).det * β := by
    change 0 < (fderiv ℝ (K.toContinuousLinearMap : RawDoubleCoords → RawDoubleCoords) (Gen (ind y) y)).det * β
    rw [K.toContinuousLinearMap.hasFDerivAt.fderiv]
    exact actualPointOrientationCorrection_det_pos β (laws.2.1 _ _)
  exact ⟨dk, actual_double_corrected_overlap_positive x d n hn Gen A laws
      (ind p) (ind y) y bp kp c k (Φsub hy) ⟨kp,trivial⟩
      f K f0 (fun _ => rfl) df K.toContinuousLinearMap.differentiableAt di dk pf kr⟩
#print axioms actual_signed_product_factor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
