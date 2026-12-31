import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsConeAndEndNormalForms
import KnotHolonomy.ProofExecution20261113.OriginalNormalUniformizationPullsBackTheActualAngularAndRadialForms
import KnotHolonomy.ProofExecution20261113.OriginalNativeCorePairSuppliesItsActualCompletedAxisCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSurfaceKeepsItsActualFramedReduction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open MeasureTheory
open scoped BigOperators
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open ASDGeometry ASDAdjoint
open OriginalNativeCorePairSuppliesItsActualCompletedAxisCurvature
open OriginalNormalUniformizationPullsBackTheActualAngularAndRadialForms

open private pairDeterminesVector projectionZero pointCoordinates from
  KnotHolonomy.ProofExecution20261113.OriginalNormalUniformizationPullsBackTheActualAngularAndRadialForms
open private complement_inclusion_has_invertible_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsConeAndEndNormalForms

namespace KnotHolonomy.ProofExecution20261113.OriginalOneMeasuredNormalChartReadsThePhysicalPlateau

universe u

variable {K : Representative} {d : ImmersedDisk K}

private abbrev between (G G' : Completion.Geometry d) (q : Complement G') :=
  @mfderiv ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) (Complement G')
    (ASDGeometry.complementTopology G') (ASDGeometry.complementCharts G')
    (Model 4) _ _ (Model 4) _ (𝓡 4) (Complement G)
    (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G)
    (id : Complement G' → Complement G) q

private theorem transfer_vector (G G' : Completion.Geometry d)
    (hAtlas : G'.ambientCharts.atlas = G.ambientCharts.atlas)
    (C : AdaptedNormalChart G) (C' : AdaptedNormalChart G')
    (hC : C'.chart = C.chart) (z : Model 4)
    (hz : z ∈ C.chart.source) (hz' : z ∈ C'.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (u : Model 4) :
    between G G' (normalChartPoint G' C' z hz' hn) (normalChartVector G' C' z hz' hn u) =
      normalChartVector G C z hz hn u := by
  let E := Model 4
  let P := Complement G
  let P' := Complement G'
  let D := between G G'
  let W := Completion.Ambient d
  let A := G.ambientCharts
  let B := G'.ambientCharts
  let I := 𝓡 4
  let incA : P → W := Subtype.val
  let incB : P' → W := Subtype.val
  let IA (q : P) :=
    @mfderiv ℝ _ E _ _ E _ I P (ASDGeometry.complementTopology G)
      (ASDGeometry.complementCharts G) E _ _ E _ I W _ A incA q
  let IB (q : P') :=
    @mfderiv ℝ _ E _ _ E _ I P' (ASDGeometry.complementTopology G')
      (ASDGeometry.complementCharts G') E _ _ E _ I W _ B incB q
  let J (p : W) := @mfderiv ℝ _ E _ _ E _ I W _ B E _ _ E _ I W _ A (id : W → W) p
  obtain ⟨e, he⟩ :=
    OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
      W A B G.ambientManifold hAtlas
  have hBA : @ContMDiff ℝ _ E _ _ E _ I W _ B E _ _ E _ I W _ A ∞ id := by
    have h := @Diffeomorph.contMDiff_invFun ℝ _ E _ _ E _ _ E _ E _ I I W _ A W _ B ∞ e
    rw [he] at h
    exact h
  have hDiff (p : W) :
      @MDifferentiableAt ℝ _ E _ _ E _ I W _ B E _ _ E _ I W _ A id p :=
    @ContMDiff.mdifferentiableAt ℝ _ E _ _ E _ I W _ B E _ _ E _ I W _ A id p ∞ hBA (by simp)
  obtain ⟨_, _, hIncl⟩ :=
    OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
      W A B G.complementOpen G.ambientManifold G'.ambientManifold hAtlas
  have hInclude (q : P') : (IA q).comp (D q) = (J q.val).comp (IB q) :=
    hIncl q
  have hInvA (q : P) : (IA q).IsInvertible := complement_inclusion_has_invertible_derivative G q
  have hInvB (q : P') : (IB q).IsInvertible := complement_inclusion_has_invertible_derivative G' q

  -- The same argument applies to a normal chart and to either actual end map.
  have liftVector {F H X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
      (I₀ : ModelWithCorners ℝ F H) (f : X → W) (x : X) (q : P') (hq : f x = q.val)
      (hf : @MDifferentiableAt ℝ _ F _ _ H _ I₀ X _ _ E _ _ E _ I W _ B f x)
      (v : TangentSpace I₀ x) :
      D q ((IB q).inverse
        (@mfderiv ℝ _ F _ _ H _ I₀ X _ _ E _ _ E _ I W _ B f x v)) =
      (IA q).inverse (@mfderiv ℝ _ F _ _ H _ I₀ X _ _ E _ _ E _ I W _ A f x v) := by
    let dfB := @mfderiv ℝ _ F _ _ H _ I₀ X _ _ E _ _ E _ I W _ B f x v
    let dfA := @mfderiv ℝ _ F _ _ H _ I₀ X _ _ E _ _ E _ I W _ A f x v
    let u := (IB q).inverse dfB
    have hChain := @mfderiv_comp ℝ _ F _ _ H _ I₀ X _ _ E _ _ E _ I W _ B
      E _ _ E _ I W _ A f x id (hDiff (f x)) hf
    have hApply : J (f x) dfB = dfA := (DFunLike.congr_fun hChain v).symm
    have hEq : IA q (D q u) = J q.val (IB q u) := DFunLike.congr_fun (hInclude q) u
    have hBu : IB q u = dfB := (hInvB q).self_apply_inverse dfB
    rw [hBu] at hEq
    have hAtPoint : J (f x) dfB = J q.val dfB := congrArg (fun y => J y dfB) hq
    apply (hInvA q).injective
    change IA q (D q u) = IA q ((IA q).inverse dfA)
    rw [(hInvA q).self_apply_inverse, hEq, ← hAtPoint]
    exact hApply

  rcases C with ⟨c,hc,hc',hs⟩
  rcases C' with ⟨c',hd,hd',hs'⟩
  change c' = c at hC
  subst c'
  let _ := B
  have h := ((hd z hz').contMDiffAt (c.open_source.mem_nhds hz')).mdifferentiableAt (by simp)
  exact liftVector I c z (normalChartPoint G' ⟨c,hd,hd',hs'⟩ z hz' hn)
    rfl h ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)

private def hx (a : Model 2) : Model 4 := WithLp.toLp 2 ![a 0,a 1,0,0]

private theorem hx_base (a : Model 2) : baseCoordinates (hx a) = a := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [hx,baseCoordinates,EuclideanSpace.basisFun_apply]

private theorem hx_normal (a : Model 2) : normalProjection (hx a) = 0 :=
  (projectionZero _).mpr ⟨rfl,rfl⟩

private theorem hx_unique (z : Model 4) (h : z 2 = 0 ∧ z 3 = 0) :
    hx (baseCoordinates z) = z :=
  pairDeterminesVector (hx_base _) ((hx_normal _).trans ((projectionZero z).mpr h).symm)

private theorem hx_axis (ν : ℕ) (a : Model 2) :
    normalUniformizingCoordinates ν (hx a) = hx a := by
  have h := pointCoordinates ν (hx a)
  exact pairDeterminesVector h.1 ((h.2.2.2.mpr (hx_normal _)).trans (hx_normal _).symm)

private theorem hx_derivative (ν : ℕ) (hν : 0 < ν) (z : Model 4) (hz : normalProjection z ≠ 0)
    (a : Model 2) : fderiv ℝ (normalUniformizingCoordinates ν) z (hx a) = hx a := by
  have h := ((normalUniformizationPullsBackTheActualAngularAndRadialForms ν hν).2.1 z hz).2.2.2 (hx a)
  exact pairDeterminesVector h.1 (h.2.1.trans (by rw [hx_normal,map_zero]))

private theorem transfer_lift (G G' : Completion.Geometry d)
    (hAtlas : G'.ambientCharts.atlas = G.ambientCharts.atlas)
    (C : AdaptedNormalChart G) (C' : AdaptedNormalChart G')
    (hC : C'.chart = C.chart)
    (ν : ℕ) (hν : 0 < ν) (z : OffAxisSource ν C') :
    let X := normalUniformizingCoordinates ν z.val
    ∃ (hz : X ∈ C.chart.source) (hn : ¬ (X 2 = 0 ∧ X 3 = 0)),
      coverPoint ν C' z = normalChartPoint G C X hz hn ∧
      ∀ a : Model 2, between G G' (coverPoint ν C' z) (coverTangent ν C' z (hx a)) =
        normalChartVector G C X hz hn (hx a) := by
  intro X
  obtain ⟨hn',_,hx',hn,_,hv⟩ :=
    ((normalUniformizationPullsBackTheActualAngularAndRadialForms ν hν).2.2 G' C').2 z
  have hX : X ∈ C.chart.source := by rw [← hC]; exact hx'
  refine ⟨hX,hn,?_,?_⟩
  · apply Subtype.ext
    change C'.chart X = C.chart X
    rw [hC]
  · intro a
    have hw := hv (hx a)
    rw [hx_derivative ν hν z.val hn'] at hw
    refine (congrArg (fun v : Model 4 => between G G' (coverPoint ν C' z) v) hw).trans ?_
    exact transfer_vector G G' hAtlas C C' hC X hX hx' hn (hx a)

variable {ν : ℕ} {omega : ℝ}

private abbrev Raw (d : ImmersedDisk K) (ν : ℕ) (omega : ℝ) := ASDSetup.Raw.{u} d ν omega
private abbrev Coeff (d : ImmersedDisk K) := Completion.Surface d → Model 2 → ℝ
private abbrev e₀ := (EuclideanSpace.basisFun (Fin 2) ℝ) 0
private abbrev e₁ := (EuclideanSpace.basisFun (Fin 2) ℝ) 1

private theorem hx₀ : hx e₀ = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 0 := by
  change hx e₀ = EuclideanSpace.basisFun (Fin 4) ℝ 0
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [hx,e₀,EuclideanSpace.basisFun_apply]

private theorem hx₁ : hx e₁ = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 1 := by
  change hx e₁ = EuclideanSpace.basisFun (Fin 4) ℝ 1
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [hx,e₁,EuclideanSpace.basisFun_apply]

/-- Only entry (0,1) of the physical plateau is needed. -/
private def Plateau (S : Raw.{u} d ν omega) (F : ASDClosedGraph.TwoForm S.bundle)
    (V : Set (Completion.Ambient d)) (k : Coeff d) : Prop :=
  ∀ t : Completion.Surface d, let C := S.metricData.normalCharts t;
    ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
    C.chart z ∈ V →
    ∀ q : Complement S.completion, q.val = C.chart z →
      ∃ hR : q.val ∈ S.normalReduction.neighborhood, ∀ a : S.bundle.Fiber q,
        AdjointFiber.toEnd _ (F q ![normalChartVector S.completion C z hz hn (hx e₀),
          normalChartVector S.completion C z hz hn (hx e₁)]) a =
            (k t (baseCoordinates z) : ℂ) •
              ASDReference.residueAction S.bundle S.normalReduction ⟨q.val,hR⟩ a

private abbrev Moves (S R : Raw.{u} d ν omega)
    (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber)
    (F : ASDClosedGraph.TwoForm S.bundle) (F' : ASDClosedGraph.TwoForm R.bundle) : Prop :=
  ∀ (q : Complement R.completion) (v w : Model 4) (a : R.bundle.Fiber q),
    cast (congrFun hF q.val) (AdjointFiber.toEnd _ (F' q ![v,w]) a) =
      AdjointFiber.toEnd _ (F q ![between S.completion R.completion q v,
        between S.completion R.completion q w]) (cast (congrFun hF q.val) a)

private abbrev MovesAxis (S R : Raw.{u} d ν omega)
    (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber) : Prop :=
  ∀ (q : Completion.Ambient d)
    (h : q ∈ S.normalReduction.neighborhood) (h' : q ∈ R.normalReduction.neighborhood)
    (k : ℂ) (a : R.bundle.AmbientFiber q),
    cast (congrFun hF q) (k • ASDReference.residueAction R.bundle R.normalReduction ⟨q,h'⟩ a) =
      k • ASDReference.residueAction S.bundle S.normalReduction ⟨q,h⟩ (cast (congrFun hF q) a)

private theorem cast_residue {M : Type} {V V' : M → Type u}
    (hV : V' = V)
    (n : ∀ p, NormedAddCommGroup (V p)) (n' : ∀ p, NormedAddCommGroup (V' p))
    (hn : HEq n' n)
    (h : letI := n; ∀ p, InnerProductSpace ℂ (V p))
    (h' : letI := n'; ∀ p, InnerProductSpace ℂ (V' p))
    (hh : HEq h' h) (q : M)
    (P : letI := n; letI := h; V q →L[ℂ] V q)
    (P' : letI := n'; letI := h'; V' q →L[ℂ] V' q)
    (hP : HEq P' P) (k : ℂ) (a : V' q) :
    cast (congrFun hV q) (letI := n'; letI := h';
      k • (Complex.I • ((2 : ℂ) • P' a - a))) =
      (letI := n; letI := h; let v := cast (congrFun hV q) a;
       k • (Complex.I • ((2 : ℂ) • P v - v))) := by
  cases hV
  cases hn
  cases hh
  cases hP
  rfl

private theorem measured_residue (S R : Raw.{u} d ν omega)
    (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber)
    (hN : R.normalReduction.neighborhood = S.normalReduction.neighborhood) :
    let W := Completion.Ambient d
    let A := S.completion.ambientCharts
    let B := R.completion.ambientCharts
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner S.bundle
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner R.bundle
    HEq (@NativeSU2Bundle.normedFiber W _ B newBundle)
      (@NativeSU2Bundle.normedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.hermitianFiber W _ B newBundle)
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) →
    (∀ q : R.normalReduction.neighborhood, HEq (R.normalReduction.projection q)
      (S.normalReduction.projection ⟨q.val, Eq.mp
        (congrArg (fun V : TopologicalSpace.Opens W => q.val ∈ V) hN) q.property⟩)) →
    MovesAxis S R hF := by
  intro W A B outer inner oldBundle newBundle hn hh hP q h h' k a
  exact cast_residue hF
    (@NativeSU2Bundle.normedFiber W _ A oldBundle)
    (@NativeSU2Bundle.normedFiber W _ B newBundle) hn
    (@NativeSU2Bundle.hermitianFiber W _ A oldBundle)
    (@NativeSU2Bundle.hermitianFiber W _ B newBundle) hh q
    (S.normalReduction.projection ⟨q,h⟩) (R.normalReduction.projection ⟨q,h'⟩)
    (hP ⟨q,h'⟩) k a

private theorem inj_cast {A B : Type u} (h : A = B) : Injective (cast h) := by
  subst B
  exact fun _ _ he => he

private theorem first_residue (R : Raw.{u} d ν omega) (hR : R.GeometryConditions)
    (t : Completion.Surface d) (z : OffAxisSource ν (R.atlas.charts t).chart)
    (k : ℝ) :
    let C := R.atlas.charts t
    let q := coverPoint ν C.chart z
    ∀ (h : q.val ∈ R.normalReduction.neighborhood) (T : ASDAdjoint.Fiber R.bundle q),
      (∀ a : R.bundle.Fiber q, AdjointFiber.toEnd _ T a =
        (k : ℂ) • ASDReference.residueAction R.bundle R.normalReduction ⟨q.val,h⟩ a) →
      (nativeAxisFirstRead (C.fiberIsometry z T)).im = k := by
  intro C q h T hT
  let e := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let v := (C.unitaryFrame z).symm e
  have he : C.unitaryFrame z v = e := (C.unitaryFrame z).apply_symm_apply _
  let pv : R.bundle.Fiber (coverPoint ν C.chart z) := R.normalReduction.projection ⟨q.val,h⟩ v
  have hP : C.unitaryFrame z pv = e := by
    refine (hR.atlasReduction.2 t z h v).trans ?_
    change WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then C.unitaryFrame z v 0 else 0) = e
    rw [he]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [e,EuclideanSpace.basisFun_apply]
  change (AdjointFiber.toEnd _ (C.fiberIsometry z T) e 0).im = k
  rw [C.frame_conjugation]
  change (C.unitaryFrame z (AdjointFiber.toEnd _ T v) 0).im = k
  rw [hT]
  change (C.unitaryFrame z ((k : ℂ) •
      (Complex.I • ((2 : ℂ) • pv - v))) 0).im = k
  rw [map_smul,map_smul,map_sub,map_smul,hP,he,two_smul,add_sub_cancel_right]
  simp [PiLp.smul_apply,e,EuclideanSpace.basisFun_apply]

private theorem read_plateau (S R : Raw.{u} d ν omega)
    (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber)
    (hN : R.normalReduction.neighborhood = S.normalReduction.neighborhood)
    (hAtlas : R.completion.ambientCharts.atlas = S.completion.ambientCharts.atlas)
    (hNormal : ∀ t, (R.metricData.normalCharts t).chart = (S.metricData.normalCharts t).chart)
    (hR : R.GeometryConditions) (hν : 0 < ν)
    (F : ASDClosedGraph.TwoForm S.bundle) (F' : ASDClosedGraph.TwoForm R.bundle)
    (hm : Moves S R hF F F') (ha : MovesAxis S R hF)
    (V : Set (Completion.Ambient d)) (k : Coeff d) (hp : Plateau S F V k)
    (t : Completion.Surface d) (z : OffAxisSource ν (R.atlas.charts t).chart) :
    let C := R.atlas.charts t
    let q := coverPoint ν C.chart z
    q.val ∈ V →
      (nativeAxisFirstRead (C.fiberIsometry z
        (F' q ![coverTangent ν C.chart z (hx e₀),coverTangent ν C.chart z (hx e₁)]))).im =
        k t (baseCoordinates z.val) := by
  intro C q hq
  let C₀ := S.metricData.normalCharts t
  let X := normalUniformizingCoordinates ν z.val
  have hC : C.chart.chart = C₀.chart :=
    (congrArg AdaptedNormalChart.chart (hR.atlasReduction.1 t)).trans (hNormal t)
  obtain ⟨hz,hn,hzq,hv⟩ := transfer_lift S.completion R.completion hAtlas C₀ C.chart hC ν hν z
  have hu : q.val = C₀.chart X := congrArg Subtype.val hzq
  obtain ⟨h₀,hpp⟩ := hp t X hz hn (hu ▸ hq) q hu
  have h₁ : q.val ∈ R.normalReduction.neighborhood := by rw [hN]; exact h₀
  apply first_residue R hR t z _ h₁
  intro a
  apply inj_cast (congrFun hF q.val)
  rw [hm q _ _ a, ha q.val h₀ h₁, hv e₀, hv e₁]
  have hb : baseCoordinates X = baseCoordinates z.val :=
    ((normalUniformizationPullsBackTheActualAngularAndRadialForms ν hν).1 z.val).1
  have he := hpp (cast (congrFun hF q.val) a)
  rw [hb] at he
  exact he

theorem first_on_regular_lift :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{u} d ν omega)
    (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber),
    R.normalReduction.neighborhood = S.normalReduction.neighborhood →
    R.completion.ambientCharts.atlas = S.completion.ambientCharts.atlas →
    (∀ t, (R.metricData.normalCharts t).chart = (S.metricData.normalCharts t).chart) →
    R.GeometryConditions → 0 < ν →
    ∀ (F : ASDClosedGraph.TwoForm S.bundle) (F' : ASDClosedGraph.TwoForm R.bundle),
    let G := S.completion
    let G' := R.completion
    let dComp (q : Complement G') :=
      @mfderiv ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) (Complement G')
        (ASDGeometry.complementTopology G') (ASDGeometry.complementCharts G')
        (Model 4) _ _ (Model 4) _ (𝓡 4) (Complement G)
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G)
        (id : Complement G' → Complement G) q
    let horizontal (a : Model 2) : Model 4 := WithLp.toLp 2 ![a 0,a 1,0,0]
    let a₀ := (EuclideanSpace.basisFun (Fin 2) ℝ) 0
    let a₁ := (EuclideanSpace.basisFun (Fin 2) ℝ) 1
    (∀ (q : Complement R.completion) (v w : Model 4) (a : R.bundle.Fiber q),
        cast (congrFun hF q.val) (AdjointFiber.toEnd _ (F' q ![v,w]) a) =
          AdjointFiber.toEnd _ (F q ![dComp q v,
            dComp q w]) (cast (congrFun hF q.val) a)) →
    (∀ (q : Completion.Ambient d)
        (h : q ∈ S.normalReduction.neighborhood) (h' : q ∈ R.normalReduction.neighborhood)
        (k : ℂ) (a : R.bundle.AmbientFiber q),
        cast (congrFun hF q) (k • ASDReference.residueAction R.bundle R.normalReduction ⟨q,h'⟩ a) =
          k • ASDReference.residueAction S.bundle S.normalReduction ⟨q,h⟩ (cast (congrFun hF q) a)) →
    ∀ (V : Set (Completion.Ambient d)) (k : Completion.Surface d → Model 2 → ℝ),
    (∀ t : Completion.Surface d, let C := S.metricData.normalCharts t;
        ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        C.chart z ∈ V →
        ∀ q : Complement S.completion, q.val = C.chart z →
          ∃ hR : q.val ∈ S.normalReduction.neighborhood, ∀ a : S.bundle.Fiber q,
            AdjointFiber.toEnd _ (F q ![normalChartVector S.completion C z hz hn (horizontal a₀),
              normalChartVector S.completion C z hz hn (horizontal a₁)]) a =
                (k t (baseCoordinates z) : ℂ) •
                  ASDReference.residueAction S.bundle S.normalReduction ⟨q.val,hR⟩ a) →
    ∀ (t : Completion.Surface d) (z : OffAxisSource ν (R.atlas.charts t).chart),
    let C := R.atlas.charts t
    let q := coverPoint ν C.chart z
    q.val ∈ V →
      (nativeAxisFirstRead (C.fiberIsometry z
        (F' q ![coverTangent ν C.chart z (horizontal a₀),
          coverTangent ν C.chart z (horizontal a₁)]))).im =
        k t (baseCoordinates z.val) := by
  intro K d ν omega S R hF hN hAtlas hNormal hR hν F F'
    G G' dComp horizontal a₀ a₁ hm ha V k hp t z
  exact read_plateau S R hF hN hAtlas hNormal hR hν F F' hm ha V k hp t z

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{u} d ν omega)
    (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber),
    R.normalReduction.neighborhood = S.normalReduction.neighborhood →
    R.completion.ambientCharts.atlas = S.completion.ambientCharts.atlas →
    (∀ t, (R.metricData.normalCharts t).chart = (S.metricData.normalCharts t).chart) →
    R.GeometryConditions → 0 < ν →
    ∀ (F : ASDClosedGraph.TwoForm S.bundle) (F' : ASDClosedGraph.TwoForm R.bundle),
    let G := S.completion
    let G' := R.completion
    let dComp (q : Complement G') :=
      @mfderiv ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) (Complement G')
        (ASDGeometry.complementTopology G') (ASDGeometry.complementCharts G')
        (Model 4) _ _ (Model 4) _ (𝓡 4) (Complement G)
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G)
        (id : Complement G' → Complement G) q
    let horizontal (a : Model 2) : Model 4 := WithLp.toLp 2 ![a 0,a 1,0,0]
    let a₀ := (EuclideanSpace.basisFun (Fin 2) ℝ) 0
    let a₁ := (EuclideanSpace.basisFun (Fin 2) ℝ) 1
    (∀ (q : Complement R.completion) (v w : Model 4) (a : R.bundle.Fiber q),
        cast (congrFun hF q.val) (AdjointFiber.toEnd _ (F' q ![v,w]) a) =
          AdjointFiber.toEnd _ (F q ![dComp q v,
            dComp q w]) (cast (congrFun hF q.val) a)) →
    (∀ (q : Completion.Ambient d)
        (h : q ∈ S.normalReduction.neighborhood) (h' : q ∈ R.normalReduction.neighborhood)
        (k : ℂ) (a : R.bundle.AmbientFiber q),
        cast (congrFun hF q) (k • ASDReference.residueAction R.bundle R.normalReduction ⟨q,h'⟩ a) =
          k • ASDReference.residueAction S.bundle S.normalReduction ⟨q,h⟩ (cast (congrFun hF q) a)) →
    ∀ (V : Set (Completion.Ambient d)) (k : Completion.Surface d → Model 2 → ℝ),
    (∀ t : Completion.Surface d, let C := S.metricData.normalCharts t;
        ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        C.chart z ∈ V →
        ∀ q : Complement S.completion, q.val = C.chart z →
          ∃ hR : q.val ∈ S.normalReduction.neighborhood, ∀ a : S.bundle.Fiber q,
            AdjointFiber.toEnd _ (F q ![normalChartVector S.completion C z hz hn (horizontal a₀),
              normalChartVector S.completion C z hz hn (horizontal a₁)]) a =
                (k t (baseCoordinates z) : ℂ) •
                  ASDReference.residueAction S.bundle S.normalReduction ⟨q.val,hR⟩ a) →
    ∀ (t : Completion.Surface d) (z : OffAxisSource ν (R.atlas.charts t).chart),
    let C := R.atlas.charts t
    let q := coverPoint ν C.chart z
    q.val ∈ V →
      (nativeAxisFirstRead (C.fiberIsometry z
        (F' q ![coverTangent ν C.chart z (horizontal a₀),
          coverTangent ν C.chart z (horizontal a₁)]))).im =
        k t (baseCoordinates z.val) := first_on_regular_lift.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneMeasuredNormalChartReadsThePhysicalPlateau
