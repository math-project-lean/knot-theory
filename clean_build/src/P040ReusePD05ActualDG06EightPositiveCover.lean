-- Original retained source proof, rechecked on fixed V001; import paths and warning policy only adapted.
import P040ReusePD05ActualSignedProductFactor
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ProductChartPositiveOverlap
import P040ReusePD05OriginalEightPhysicalFiniteReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OrderedPhysicalAxes
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError false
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
local notation "sG" => actualDoubleGeneratorCalibration x d n hn

/-- Original ordered block axes, actual DG06 rectangle covers, and the genuine
signed local eight cube induce the unique rational positive class. -/
theorem actual_DG06_original_eight_positive_cover
    [A : ChartedSpace RawDoubleCoords (ActualAuxiliaryDouble x d n hn)]
    [IsManifold 𝓘(ℝ,RawDoubleCoords) ∞ (ActualAuxiliaryDouble x d n hn)]
    [CompactSpace (ActualAuxiliaryDouble x d n hn)] [T2Space (ActualAuxiliaryDouble x d n hn)]
    (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (M) (E))
    (laws : ProducedGeneratorOrientationLaws x d n hn Gen A)
    (ind : (M) → ActualDoubleGenerator x d n hn) (indAt : ∀ p, Gen (ind p) = chartAt (E) p)
    (G : FibreTensor («M»:=(M)) 𝓘(ℝ,RawDoubleCoords)) (sm : ChartSmoothTensorOn 𝓘(ℝ,RawDoubleCoords) G univ)
    (sy : ∀ q u v, G q u v = G q v u) (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    (L : (E) ≃L[ℝ] Coord 4)
    (K O : Set ((M) × (M))) (kc : IsCompact K) (oo : IsOpen O) (ko : K ⊆ O)
    (W : (M) → Set (M)) (wo : ∀ p, IsOpen (W p)) (wp : ∀ p, p ∈ W p)
    (R : (M) → (E) →L[ℝ] (E))
    (sg : ∀ p y, y ∈ W p → 0 < (R p).det * sG (ind p) (Gen (ind p) y)) :
    let a₀ := fun p : M => signedNativePointChart (Gen (ind p)) (sG (ind p) (Gen (ind p) p)) (laws.2.1 _ _)
    let a := fun p : (M) × (M) => convertChartModel nativeDoubleEight ((a₀ p.1).prod (a₀ p.2))
    let m : ∀ p : M, p ∈ (a₀ p).source := fun p => ⟨(indAt p).symm ▸ mem_chart_source (E) p,trivial⟩
    let ac : ∀ p, p ∈ (a p).source := fun p => ⟨⟨m p.1,m p.2⟩,trivial⟩
    ∃ (P : (p : K) → ClosedNativePatch 𝓘(ℝ,RawDoubleCoords) G (ordinaryManifoldChart L p.val.1) p.val.1)
      (Q : (p : K) → ClosedNativePatch 𝓘(ℝ,RawDoubleCoords) G (ordinaryManifoldChart L p.val.2) p.val.2)
      (s : Finset K),
      let X := fun i : K => (P i).carrier ×ˢ (Q i).carrier
      let T := ⋃ i ∈ s, X i
      (∀ p : K, p.val ∈ (P p).inside ×ˢ (Q p).inside ∧ X p ⊆ O) ∧
      K ⊆ interior T ∧ IsCompact T ∧ closure T ⊆ O ∧ EightFiniteGeometry a X ∧
      (∀ j, 8 < j → Subsingleton (supportH j T)) ∧ allPointRestrictionInjective 8 T ∧
      ∃! z : supportH 8 T, positiveReadback 8 (trueEightPointOrientation a ac) z := by
  classical
  dsimp only
  let a₀ := fun p : M => signedNativePointChart (Gen (ind p)) (sG (ind p) (Gen (ind p) p)) (laws.2.1 _ _)
  let a := fun p : (M) × (M) => convertChartModel nativeDoubleEight ((a₀ p.1).prod (a₀ p.2))
  have ap (p : M) : p ∈ (a₀ p).source := ⟨(indAt p).symm ▸ mem_chart_source (E) p,trivial⟩
  let ac : ∀ p, p ∈ (a p).source := fun p => ⟨⟨ap p.1,ap p.2⟩,trivial⟩
  obtain ⟨P,Q,s,fit,cover,stars⟩ := eight_factor_stars_in_windows 𝓘(ℝ,RawDoubleCoords) G sm sy pos
    (ordinaryManifoldChart L) (ordinaryManifoldChart_center L) K O kc oo ko
    (fun p => W p.val.1) (fun p => W p.val.2) (fun _ => wo _) (fun _ => wo _) (fun _ => wp _) (fun _ => wp _)
  let X := fun i : K => (P i).carrier ×ˢ (Q i).carrier
  refine ⟨P,Q,s,fun p => ⟨(fit p).1,(fit p).2.1⟩,cover.1,cover.2.1,cover.2.2,?_⟩
  suffices geom : EightFiniteGeometry a X by
    exact ⟨geom,originalEightPhysicalFinitePositive a ac X
      (fun i => (P i).carrier_compact.prod (Q i).carrier_compact) geom s⟩
  intro b bne ne
  obtain ⟨i,hi⟩ := bne
  let U := ⋂ j ∈ (b : Set K),(P j).carrier
  let V := ⋂ j ∈ (b : Set K),(Q j).carrier
  let Z := ⋂ j ∈ (b : Set K),X j
  have eq : closedStarIntersection X b = Z := by ext y; simp [closedStarIntersection,Z]
  rw [eq] at ne
  obtain ⟨r,hr⟩ := ne
  have pr : Z = U ×ˢ V := rectangle_iInter _ _ _
  have rP : r ∈ U ×ˢ V := pr ▸ hr
  have tu : U ⊆ (P i).carrier := fun _ hw => mem_iInter₂.mp hw i hi
  have tv : V ⊆ (Q i).carrier := fun _ hw => mem_iInter₂.mp hw i hi
  have st := stars (b : Set K) i hi r hr
  obtain ⟨e,es,estar,ep⟩ := actual_signed_product_factor x d n hn Gen laws ind indAt G sm sy pos L i.val.1
    (P i) U tu r.1 rP.1 st.1 (R i.val.1) (fun y hy => sg _ y ((fit i).2.2.1 (tu hy)))
  obtain ⟨f,fs,fstar,fp⟩ := actual_signed_product_factor x d n hn Gen laws ind indAt G sm sy pos L i.val.2
    (Q i) V tv r.2 rP.2 st.2 (R i.val.2) (fun y hy => sg _ y ((fit i).2.2.2 (tv hy)))
  let c := convertChartModel nativeDoubleEight (e.prod f)
  refine ⟨c,?_⟩
  change closedStarIntersection X b ⊆ c.source ∧ _ ∧ _
  rw [eq,pr]
  refine ⟨fun z hz => ⟨⟨es hz.1,fs hz.2⟩,trivial⟩,?_,?_⟩
  · intro z hz α β ha hb hs
    obtain ⟨p,hp,rfl⟩ := hz
    obtain ⟨u,hu,eu⟩ := estar (mem_image_of_mem e hp.1) ha hb hs
    obtain ⟨v,hv,ev⟩ := fstar (mem_image_of_mem f hp.2) ha hb hs
    refine ⟨(u,v),⟨hu,hv⟩,?_⟩
    change nativeDoubleEight (e u,f v) = α • 0 + β • nativeDoubleEight (e p.1,f p.2)
    rw [eu,ev]
    simp only [smul_zero,zero_add]
    exact nativeDoubleEight.map_smul β (e p.1,f p.2)
  · intro p hp
    have ep' := ep p.1 hp.1
    have fp' := fp p.2 hp.2
    exact actual_product_chart_positive_overlap nativeDoubleEight e (a₀ p.1) f (a₀ p.2)
      p.1 p.2 ep'.1 fp'.1 ep'.2 fp'.2
#print axioms actual_DG06_original_eight_positive_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
