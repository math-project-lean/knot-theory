import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
import KnotHolonomy.ProofExecution20261113.OriginalSameBaselineMatchesBothEntireEnds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.ProofExecution20261113
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeEndTubeProjectionPreservesTheLongitudinalCovector

open private open_immersion_has_invertible_differential openEndEmbedding openEndImmersion from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents

private abbrev Cylinder := Source × Completion.PositiveTime
local notation "IT" => sourceModel.prod 𝓘(ℝ, ℝ)
local notation "IE" => Completion.ambientEndModel

private def spatial (k : Representative) : Cylinder → UnitS3 × Completion.PositiveTime :=
  Prod.map (tubeMap k) id

private def zeroSection : Source → Source := fun w => (w.1, 0)

private def center : Cylinder → Cylinder := Prod.map zeroSection id

private def native {K : Representative} (d : ImmersedDisk K) (e : Bool) :
    Cylinder → Completion.Ambient d :=
  openEndMap (d := d) e ∘ spatial (ASDGeometry.endKnot (K := K) e)

private theorem spatialSmooth (k : Representative) :
    ContMDiff IT IE ∞ (spatial k) :=
  (tubeMap_contMDiff k).prodMap contMDiff_id

private theorem spatialDerivative (k : Representative) (x : Cylinder)
    (v : TangentSpace IT x) :
    mfderiv IT IE (spatial k) x v =
      (mfderiv sourceModel (𝓡 3) (tubeMap k) x.1 v.1, v.2) := by
  have hm := (tubeMap_contMDiff k x.1).mdifferentiableAt (by simp)
  unfold spatial
  rw [mfderiv_prodMap hm mdifferentiableAt_id, mfderiv_id]
  rfl

private theorem spatialOnto (k : Representative) (x : Cylinder)
    (hx : ‖x.1.2‖ < innerRadius k) :
    Function.Surjective (mfderiv IT IE (spatial k) x) := by
  have ht : x.1 ∈ (tubeDomainOpen k : Set Source) :=
    (hx.trans (innerRadius_lt_outerRadius k)).trans (outerRadius_lt_tubeRadius k)
  have hs : Function.Surjective (mfderiv sourceModel (𝓡 3) (tubeMap k) x.1) :=
    ((tubeMap_isLocalDiffeomorphOn k ⟨x.1, ht⟩).mfderivToContinuousLinearEquiv
      (by simp)).surjective
  intro v
  obtain ⟨u, hu⟩ := hs v.1
  refine ⟨(u, v.2), ?_⟩
  rw [spatialDerivative]
  exact Prod.ext hu rfl

private theorem zeroSmooth : ContMDiff sourceModel sourceModel ∞ zeroSection :=
  contMDiff_fst.prodMk contMDiff_const

private theorem centerSmooth : ContMDiff IT IT ∞ center :=
  zeroSmooth.prodMap contMDiff_id

-- Retaining the first component at the differential level is essential
-- because the form on the core is evaluated on an actual tangent vector.
private theorem retainLongitude (x : Cylinder) (v : TangentSpace IT x) :
    (mfderiv IT IT center x v).1.1 = v.1.1 := by
  have h := (zeroSmooth x.1).mdifferentiableAt (by simp)
  unfold center
  rw [mfderiv_prodMap h mdifferentiableAt_id]
  change (mfderiv sourceModel sourceModel zeroSection x.1 v.1).1 = _
  unfold zeroSection
  rw [mfderiv_prodMk mdifferentiableAt_fst mdifferentiableAt_const, mfderiv_fst]
  rfl

private theorem nativeSmooth {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (e : Bool) :
    letI := G.ambientCharts
    ContMDiff IT (𝓡 4) ∞ (native d e) := by
  let _ := G.ambientCharts
  exact (openEndImmersion G e).contMDiff.comp
    (spatialSmooth (ASDGeometry.endKnot (K := K) e))

private theorem nativeDerivative :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (e : Bool) (x : Cylinder) (v : TangentSpace IT x),
      let k := ASDGeometry.endKnot (K := K) e
      mfderiv IT (𝓡 4) (native d e) x v =
        mfderiv IE (𝓡 4) (openEndMap (d := d) e) (spatial k x)
          (mfderiv sourceModel (𝓡 3) (tubeMap k) x.1 v.1, v.2) := by
  intro K d G e x v k
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hf := ((openEndImmersion G e).contMDiff (spatial k x)).mdifferentiableAt (by simp)
  have hg := (spatialSmooth k x).mdifferentiableAt (by simp)
  unfold native
  rw [mfderiv_comp_apply x hf hg v, spatialDerivative]

private theorem nativeOnto :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (e : Bool) (x : Cylinder),
      ‖x.1.2‖ < innerRadius (ASDGeometry.endKnot (K := K) e) →
      Function.Surjective (mfderiv IT (𝓡 4) (native d e) x) := by
  intro K d G e x hx
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let k := ASDGeometry.endKnot (K := K) e
  let f := openEndMap (d := d) e
  have hf := open_immersion_has_invertible_differential f
    (openEndEmbedding G e) (spatial k x) ((openEndImmersion G e).isImmersionAt _)
  intro u
  let v := (mfderiv IE (𝓡 4) f (spatial k x)).inverse u
  have hv : mfderiv IE (𝓡 4) f (spatial k x) v = u :=
    (hf.inverse_apply_eq.mp rfl).symm
  obtain ⟨w, hw⟩ := spatialOnto k x hx v
  refine ⟨w, ?_⟩
  rw [nativeDerivative G e x w]
  rw [spatialDerivative] at hw
  exact (congrArg (mfderiv IE (𝓡 4) f (spatial k x)) hw).trans hv

private theorem windowOpen (a : ℝ) :
    IsOpen {x : Cylinder | 1 < x.2.val ∧ ‖x.1.2‖ < a} := by
  have ht : Continuous (fun x : Cylinder => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hr : Continuous (fun x : Cylinder => ‖x.1.2‖) :=
    (continuous_snd.comp continuous_fst).norm
  exact (isOpen_lt continuous_const ht).inter (isOpen_lt hr continuous_const)

private theorem centerGerm {K : Representative} {d : ImmersedDisk K}
    (P : Completion.Ambient d → Completion.Ambient d) (e : Bool) (a : ℝ)
    (hP : ∀ (w : Source) (t : Completion.PositiveTime), 1 < t.val → ‖w.2‖ < a →
      P (native d e (w, t)) =
        openEndMap (d := d) e (ASDGeometry.endKnot (K := K) e w.1, t))
    (x : Cylinder) (ht : 1 < x.2.val) (hx : ‖x.1.2‖ < a) :
    P ∘ native d e =ᶠ[𝓝 x] native d e ∘ center := by
  filter_upwards [(windowOpen a).mem_nhds (show x ∈
    {y : Cylinder | 1 < y.2.val ∧ ‖y.1.2‖ < a} from ⟨ht, hx⟩)] with y hy
  let k := ASDGeometry.endKnot (K := K) e
  change P (native d e (y.1, y.2)) =
    openEndMap (d := d) e (tubeMap k (y.1.1, 0), y.2)
  rw [tubeMap_zero]
  exact hP y.1 y.2 hy.1 hy.2

private theorem nativePullback :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ ρ : ℝ,
    ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (F : Bool → ∀ p : UnitS3, TangentSpace (𝓡 3) p →L[ℝ] ℝ)
      (β : Bool → ∀ z : Circle, TangentSpace (𝓡 1) z →L[ℝ] ℝ),
    (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ v : TangentSpace Completion.ambientEndModel p,
        b (openEndMap (d := d) e p)
          (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
            F e p.1 v.1) →
    (∀ e, let k := ASDGeometry.endKnot (K := K) e
      ∀ w : Source, ‖w.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel w,
        F e (tubeMap k w) (mfderiv sourceModel (𝓡 3) (tubeMap k) w v) =
          β e w.1 v.1) →
    ∀ (e : Bool) (x : Cylinder), 1 < x.2.val → ‖x.1.2‖ < ρ / 2 →
      ∀ v : TangentSpace IT x,
        b (native d e x) (mfderiv IT (𝓡 4) (native d e) x v) =
          β e x.1.1 v.1.1 := by
  intro K d G ρ b F β hb hF e x ht hx v
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let k := ASDGeometry.endKnot (K := K) e
  rw [nativeDerivative G e x v]
  exact (hb e (spatial k x) ht
    (mfderiv sourceModel (𝓡 3) (tubeMap k) x.1 v.1, v.2)).trans
      (hF e x.1 hx v.1)

-- Transfer equality of pullbacks through a surjective tangent map.
-- The germ is used twice, once for the tangent map and once for the
-- point where the dependent covector is evaluated.
private theorem recoverCovector :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (P : Completion.Ambient d → Completion.Ambient d)
      (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (e : Bool) (x : Cylinder),
    MDifferentiableAt (𝓡 4) (𝓡 4) P (native d e x) →
    Function.Surjective (mfderiv IT (𝓡 4) (native d e) x) →
    P ∘ native d e =ᶠ[𝓝 x] native d e ∘ center →
    (∀ v : TangentSpace IT x,
      b (native d e x) (mfderiv IT (𝓡 4) (native d e) x v) =
      b (native d e (center x)) (mfderiv IT (𝓡 4) (native d e) (center x)
        (mfderiv IT IT center x v))) →
    b (native d e x) = (b (P (native d e x))).comp
      (mfderiv (𝓡 4) (𝓡 4) P (native d e x)) := by
  intro K d G P b e x hP hs hg hmatch
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let f := native d e
  have hf : ContMDiff IT (𝓡 4) ∞ f := nativeSmooth G e
  have hx := (hf x).mdifferentiableAt (by simp)
  have hz := (hf (center x)).mdifferentiableAt (by simp)
  have hc := (centerSmooth x).mdifferentiableAt (by simp)
  have hD : mfderiv IT (𝓡 4) (P ∘ f) x =
      mfderiv IT (𝓡 4) (f ∘ center) x := hg.mfderiv_eq
  have hbase : (P ∘ f) x = (f ∘ center) x := hg.self_of_nhds
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v, rfl⟩ := hs u
  change b (f x) (mfderiv IT (𝓡 4) f x v) =
    b ((P ∘ f) x) (mfderiv (𝓡 4) (𝓡 4) P (f x) (mfderiv IT (𝓡 4) f x v))
  rw [← mfderiv_comp_apply x hP hx v, hD, hbase,
    mfderiv_comp_apply x hz hc v]
  exact hmatch v

-- On the zero section the same pullback identity applies even if the
-- initial point was off the knot. No inverse on the punctured tube occurs.
private theorem readAtCenter :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (ρ : ℝ) (e : Bool)
      (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (β : ∀ z : Circle, TangentSpace (𝓡 1) z →L[ℝ] ℝ),
    (∀ x : Cylinder, 1 < x.2.val → ‖x.1.2‖ < ρ / 2 →
      ∀ v : TangentSpace IT x,
        b (native d e x) (mfderiv IT (𝓡 4) (native d e) x v) =
          β x.1.1 v.1.1) →
    ∀ x : Cylinder, 1 < x.2.val → ‖x.1.2‖ < ρ / 2 →
      ∀ v : TangentSpace IT x,
        b (native d e (center x)) (mfderiv IT (𝓡 4) (native d e) (center x)
          (mfderiv IT IT center x v)) = β x.1.1 v.1.1 := by
  intro K d G ρ e b β hread x ht hx v
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hzero : ‖(center x).1.2‖ < ρ / 2 := by
    change ‖(0 : Model 2)‖ < ρ / 2
    rw [norm_zero]
    exact (norm_nonneg x.1.2).trans_lt hx
  have hz := hread (center x) ht hzero (mfderiv IT IT center x v)
  rw [retainLongitude] at hz
  exact hz

theorem nativeEndTubeProjectionPreservesTheLongitudinalCovector :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (ρ a : ℝ) (O : Set (Completion.Ambient d))
      (P : Completion.Ambient d → Completion.Ambient d),
    IsOpen O → ContMDiffOn (𝓡 4) (𝓡 4) ∞ P O →
    ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (F : Bool → ∀ p : UnitS3, TangentSpace (𝓡 3) p →L[ℝ] ℝ)
      (β : Bool → ∀ z : Circle, TangentSpace (𝓡 1) z →L[ℝ] ℝ),
    (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ v : TangentSpace Completion.ambientEndModel p,
        b (openEndMap (d := d) e p)
          (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
            F e p.1 v.1) →
    (∀ e, let k := ASDGeometry.endKnot (K := K) e
      ∀ w : Source, ‖w.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel w,
        F e (tubeMap k w) (mfderiv sourceModel (𝓡 3) (tubeMap k) w v) =
          β e w.1 v.1) →
    ∀ e : Bool,
    let k := ASDGeometry.endKnot (K := K) e
    a < min (innerRadius k) (ρ / 2) →
    (∀ (w : Source) (t : Completion.PositiveTime), 1 < t.val → ‖w.2‖ < a →
      let y := openEndMap (d := d) e (tubeMap k w, t)
      y ∈ O ∧ P y = openEndMap (d := d) e (k w.1, t)) →
    ∀ (w : Source) (t : Completion.PositiveTime), 1 < t.val → ‖w.2‖ < a →
      let Ψ : Source × Completion.PositiveTime → Completion.Ambient d :=
        fun x => openEndMap (d := d) e (tubeMap k x.1, x.2)
      let Z : Source × Completion.PositiveTime → Source × Completion.PositiveTime :=
        fun x => ((x.1.1, 0), x.2)
      let x := (w, t)
      let y := Ψ x
      (∀ᶠ u in 𝓝 x, Function.Surjective
        (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) Ψ u) ∧
        ∀ v : TangentSpace (sourceModel.prod 𝓘(ℝ, ℝ)) u,
          b (Ψ u) (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) Ψ u v) =
            β e u.1.1 v.1.1) ∧
      (P ∘ Ψ =ᶠ[𝓝 x] Ψ ∘ Z) ∧
      (∀ v : TangentSpace (sourceModel.prod 𝓘(ℝ, ℝ)) x,
        b y (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) Ψ x v) = β e w.1 v.1.1) ∧
      b y = (b (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y) := by
  intro K d G ρ a O P hO hP b F β hb hF e k ha hcenter w t ht hw Ψ Z x y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hai : a < innerRadius k := (lt_min_iff.mp ha).1
  have har : a < ρ / 2 := (lt_min_iff.mp ha).2
  have hwindow : {u : Cylinder | 1 < u.2.val ∧ ‖u.1.2‖ < a} ∈ 𝓝 x :=
    (windowOpen a).mem_nhds ⟨ht, hw⟩
  have hread := nativePullback G ρ b F β hb hF e
  have hlocal : ∀ᶠ u in 𝓝 x, Function.Surjective (mfderiv IT (𝓡 4) Ψ u) ∧
      ∀ v : TangentSpace IT u,
        b (Ψ u) (mfderiv IT (𝓡 4) Ψ u v) = β e u.1.1 v.1.1 := by
    filter_upwards [hwindow] with u hu
    exact ⟨nativeOnto G e u (hu.2.trans hai), hread u hu.1 (hu.2.trans har)⟩
  have hproj : P ∘ Ψ =ᶠ[𝓝 x] Ψ ∘ Z :=
    centerGerm P e a (fun q s hs hq => (hcenter q s hs hq).2) x ht hw
  obtain ⟨hsurj, hx⟩ := hlocal.self_of_nhds
  have hy : y ∈ O := (hcenter w t ht hw).1
  have hPy := (hP.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)
  refine ⟨hlocal, hproj, hx, recoverCovector G P b e x hPy
    hsurj hproj ?_⟩
  intro v
  have hz := readAtCenter G ρ e b (β e) hread x ht (hw.trans har) v
  exact (hx v).trans hz.symm

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (ρ a : ℝ) (O : Set (Completion.Ambient d))
      (P : Completion.Ambient d → Completion.Ambient d),
    IsOpen O → ContMDiffOn (𝓡 4) (𝓡 4) ∞ P O →
    ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (F : Bool → ∀ p : UnitS3, TangentSpace (𝓡 3) p →L[ℝ] ℝ)
      (β : Bool → ∀ z : Circle, TangentSpace (𝓡 1) z →L[ℝ] ℝ),
    (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ v : TangentSpace Completion.ambientEndModel p,
        b (openEndMap (d := d) e p)
          (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
            F e p.1 v.1) →
    (∀ e, let k := ASDGeometry.endKnot (K := K) e
      ∀ w : Source, ‖w.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel w,
        F e (tubeMap k w) (mfderiv sourceModel (𝓡 3) (tubeMap k) w v) =
          β e w.1 v.1) →
    ∀ e : Bool,
    let k := ASDGeometry.endKnot (K := K) e
    a < min (innerRadius k) (ρ / 2) →
    (∀ (w : Source) (t : Completion.PositiveTime), 1 < t.val → ‖w.2‖ < a →
      let y := openEndMap (d := d) e (tubeMap k w, t)
      y ∈ O ∧ P y = openEndMap (d := d) e (k w.1, t)) →
    ∀ (w : Source) (t : Completion.PositiveTime), 1 < t.val → ‖w.2‖ < a →
      let Ψ : Source × Completion.PositiveTime → Completion.Ambient d :=
        fun x => openEndMap (d := d) e (tubeMap k x.1, x.2)
      let Z : Source × Completion.PositiveTime → Source × Completion.PositiveTime :=
        fun x => ((x.1.1, 0), x.2)
      let x := (w, t)
      let y := Ψ x
      (∀ᶠ u in 𝓝 x, Function.Surjective
        (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) Ψ u) ∧
        ∀ v : TangentSpace (sourceModel.prod 𝓘(ℝ, ℝ)) u,
          b (Ψ u) (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) Ψ u v) =
            β e u.1.1 v.1.1) ∧
      (P ∘ Ψ =ᶠ[𝓝 x] Ψ ∘ Z) ∧
      (∀ v : TangentSpace (sourceModel.prod 𝓘(ℝ, ℝ)) x,
        b y (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) Ψ x v) = β e w.1 v.1.1) ∧
      b y = (b (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y) := nativeEndTubeProjectionPreservesTheLongitudinalCovector

end KnotHolonomy.ProofExecution20261113.OriginalNativeEndTubeProjectionPreservesTheLongitudinalCovector
