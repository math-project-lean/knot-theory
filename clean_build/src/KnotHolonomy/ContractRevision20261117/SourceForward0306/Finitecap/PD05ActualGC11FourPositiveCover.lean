import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualFourSignedPointOverlap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05OriginalFourPhysicalFiniteReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05SmoothActualCoordinateOverlap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11ActualCapSupplier
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open GC01 GC02 GC03 GC05 GC07 GC11 PD04
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualAuxiliaryDouble x d n hn
local notation "E" => RawDoubleCoords
local notation "I" => 𝓘(ℝ,RawDoubleCoords)
local notation "sgn" => actualDoubleGeneratorCalibration x d n hn

/-- Feed the canonical GC11 closed pieces of the actual auxiliary double into
the original four-cube positive gluing. The overlap sign is derived from the
native GC01 signed calibrations and the actual GC11 normalized charts. -/
theorem actual_GC11_original_four_positive_cover
    [A : ChartedSpace RawDoubleCoords (ActualAuxiliaryDouble x d n hn)]
    [IsManifold 𝓘(ℝ,RawDoubleCoords) ∞ (ActualAuxiliaryDouble x d n hn)]
    [CompactSpace (ActualAuxiliaryDouble x d n hn)] [T2Space (ActualAuxiliaryDouble x d n hn)]
    {L : (E) ≃L[ℝ] Coord 4} {G : FibreTensor («M»:=(M)) 𝓘(ℝ,RawDoubleCoords)}
    {F N B : Set (M)} {ht : (M) → ℝ} {R : (M) → (E) →L[ℝ] (E)}
    (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (M) (E))
    (laws : ProducedGeneratorOrientationLaws x d n hn Gen (inferInstance : ChartedSpace (E) (M)))
    (ind : (M) → ActualDoubleGenerator x d n hn) (indAt : ∀ p, Gen (ind p) = chartAt (E) p)
    (D : GC11Data L G F N B ht R (fun p q => sgn (ind p) (Gen (ind p) q)))
    (sm : ChartSmoothTensorOn (I) G univ) (sy : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v) (rn : ∀ p, (R p).det ≠ 0)
    (K : Set (M)) (kc : IsCompact K) (kf : K ⊆ F) (Fc : IsClosed F)
    (U V : K → Set (M)) (uo : ∀ p, IsOpen (U p)) (vo : ∀ p, IsOpen (V p))
    (pt : ∀ p : K, p.val ∈ U p ∩ V p) :
    let a := fun p : M => convertChartModel tangentNormalSplit4.symm
      (signedNativePointChart (Gen (ind p)) (sgn (ind p) (Gen (ind p) p)) (laws.2.1 _ _))
    let ac : ∀ p, p ∈ (a p).source := fun p => ⟨⟨(indAt p).symm ▸ mem_chart_source (E) p, trivial⟩,trivial⟩
    ∃ (P : (p : K) → ClosedNativePatch (I) G (ordinaryManifoldChart L p.val) p.val) (s : Finset K),
      let T := ⋃ p ∈ s, ((P p).carrier ∩ F)
      (∀ p : K, p.val ∈ (P p).inside ∧ (P p).carrier ⊆ U p ∩ V p) ∧
      K ⊆ interior (⋃ p ∈ s, (P p).carrier) ∧ K ⊆ T ∧
      FourFiniteGeometry a (fun i => (P i).carrier ∩ F) ∧
      (∀ j, 4 < j → Subsingleton (supportH j T)) ∧ allPointRestrictionInjective 4 T ∧
      ∃! z : supportH 4 T, positiveReadback 4 (trueFourPointOrientation a ac) z := by
  classical
  dsimp only
  let a := fun p : M => convertChartModel tangentNormalSplit4.symm
    (signedNativePointChart (Gen (ind p)) (sgn (ind p) (Gen (ind p) p)) (laws.2.1 _ _))
  have source (p : M) : p ∈ (Gen (ind p)).source := by rw [indAt p]; exact mem_chart_source _ _
  let ac : ∀ p, p ∈ (a p).source := fun p => ⟨⟨source p,trivial⟩,trivial⟩
  obtain ⟨P,s,fit,cover,_,charts⟩ := canonical_typed_positive_stars D sm sy pos rn K kc kf U V uo vo pt
  have clip : K ⊆ ⋃ i ∈ s, (P i).carrier ∩ F := by
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp (interior_subset (cover hp))
    obtain ⟨hsi,hpi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hsi,hpi,kf hp⟩⟩
  refine ⟨P,s,fit,cover,clip,?_⟩
  suffices geom : FourFiniteGeometry a (fun i => (P i).carrier ∩ F) by
    exact ⟨geom,originalFourPhysicalFinitePositive a ac (fun i => (P i).carrier ∩ F)
      (fun i => (P i).carrier_compact.inter_right Fc) geom s⟩
  intro b bne tne
  obtain ⟨i,hi⟩ := bne
  let Z := (⋂ z ∈ (b : Set K), (P z).carrier) ∩ F
  have eq : closedStarIntersection (fun i : K => (P i).carrier ∩ F) b = Z := by
    ext y
    simp only [closedStarIntersection,mem_ofPred_eq,Z,mem_iInter,mem_inter_iff,Finset.mem_coe]
    exact ⟨fun h => ⟨fun j hj => (h j hj).1,(h i hi).2⟩,fun h j hj => ⟨h.1 j hj,h.2⟩⟩
  rw [eq] at tne
  obtain ⟨q,hq⟩ := tne
  obtain ⟨Φ,Φsub,Φeq,Φstar,Φpos⟩ := charts F (Or.inl rfl) (b : Set K) i hi q hq
  let J := tangentNormalSplit4.symm
  let c := Φ.toOpenPartialHomeomorph
  refine ⟨convertChartModel J c,?_⟩
  change closedStarIntersection _ b ⊆ (convertChartModel J c).source ∧ _ ∧ _
  rw [eq]
  refine ⟨fun y hy => ⟨Φsub hy,trivial⟩,?_,?_⟩
  · have S := Φstar.linear_image J.toLinearMap
    rw [map_zero] at S
    convert S using 1
    exact (Set.image_image J Φ Z).symm
  · intro p hp
    have hid := Φeq
    have kp := source p
    have bis : p ∈ (Gen (ind i.val)).source := by
      rw [indAt i.val]
      exact ((P i).location (mem_iInter₂.mp hp.1 i hi)).1.1
    let β := sgn (ind p) (Gen (ind p) p)
    let k := signedNativePointChart (Gen (ind p)) β (laws.2.1 _ _)
    have smooth_k : ContMDiffOn (I) (I) ∞ k k.source := by
      apply (actualPointOrientationCorrectionIso β (laws.2.1 _ _)).contDiff.contMDiff.comp_contMDiffOn
      have h := contMDiffOn_chart («I»:=(I)) (n:=∞) (x:=p)
      rw [←indAt p] at h
      exact h.mono inter_subset_left
    have dk := smooth_actual_coordinate_overlap c k p (Φsub hp) ⟨kp,trivial⟩ Φ.contMDiffOn_invFun smooth_k
    have di : DifferentiableAt ℝ (actualRelativeChartOverlap (Gen (ind i.val)) (Gen (ind p))) (Gen (ind i.val) p) := by
      rw [indAt i.val,indAt p]
      exact canonical_native_chart_overlap_differentiable i.val p p
        (by rw [←indAt i.val]; exact bis) (by rw [←indAt p]; exact kp)
    -- The native calibrated formula is used with its own chartAt supplier.
    dsimp only at Φeq Φpos
    let f := fun u : E =>
      R i.val (L.symm ((fderiv ℝ (fun v : Coord 4 =>
        ((P i).B.chart ((ordinaryManifoldChart L i.val).chart q,v)).2) 0)
        (normalLog (P i).B ((ordinaryManifoldChart L i.val).chart q) (L u))))
    have f0 : ∀ y, c y = f (Gen (ind i.val) y) := by
      intro y
      rw [indAt i.val]
      exact Φeq y
    have pf : 0 < (fderiv ℝ f (Gen (ind i.val) p)).det * sgn (ind i.val) (Gen (ind i.val) p) := by
      rw [indAt i.val]
      simpa only [indAt i.val] using Φpos p hp
    have df : DifferentiableAt ℝ f (Gen (ind i.val) p) := by
      by_contra bad
      rw [fderiv_zero_of_not_differentiableAt bad] at pf
      simp [ContinuousLinearMap.det] at pf
    exact actual_double_cube_overlap_positive x d n hn Gen inferInstance laws
      (ind i.val) (ind p) p bis kp c (Φsub hp) f f0 df di pf dk

#print axioms actual_GC11_original_four_positive_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
