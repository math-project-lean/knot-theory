import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula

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
open scoped _root_.Topology ContDiff Manifold Bundle Matrix
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open OriginalASDDataToCoulombQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalOuterSectionJetsReadTheActualOffAxisCoverTangent

universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
  (C : OrbifoldChart E ν omega)

/-- The normal coordinate cannot vanish at a point of the actual complement.
This uses the surface test in the adapted chart before passing to the cover. -/
private theorem normal_nonzero
    (x : Model 4) (hx : x ∈ OffAxisSource (G := G) ν C.chart) :
    ASDGeometry.normalProjection x ≠ 0 := by
  intro hz
  apply hx.2
  apply (C.chart.surface_iff _ hx.1).mpr
  have h0 : NormalCone.coverMap ν 0 = 0 := by simp [NormalCone.coverMap]
  simp only [ASDGeometry.normalUniformizingCoordinates, hz, h0, map_zero, add_zero]
  simp [ASDGeometry.tangentialProjection, EuclideanSpace.basisFun_apply]

/-- The basis-vector projection in the physical connection agrees with
the coordinate projection used by the two characters of the cover. -/
private theorem first_projection (w : SU2Model) :
    w 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0 =
      (WithLp.toLp 2 ![w 0, 0] : SU2Model) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- Evaluate the field identity at any tangent vector. No regularity is
assumed of the test field, so a section supported at a singleton suffices. -/
private theorem connection_at_vector :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
      (a : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (A : E.NativeConnection) (J D : SU2Model → SU2Model),
    (∀ w, J w = D w) →
    (∀ (s : OriginalSection E)
      (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
      (q : ASDGeometry.Complement G),
      F q (A s q (X q)) =
        mvfderiv (𝓡 4) (fun y => F y (s y)) q (X q) +
          a q (X q) • J (F q (s q))) →
    ∀ (s : OriginalSection E) (q : ASDGeometry.Complement G)
        (w : TangentSpace (𝓡 4) q),
      F q (A s q w) = mvfderiv (𝓡 4) (fun y => F y (s y)) q w +
        a q w • D (F q (s q)) := by
  classical
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro F a A J D hJD hA s q w
  let X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p :=
    fun p => if h : q = p then h ▸ w else 0
  have hx : X q = w := by simp [X]
  have ht := hA s X q
  rw [hx, hJD] at ht
  exact ht

/-- A smooth local map with the true base values and the true base
differential. The ambient equality is needed on a neighbourhood. -/
private theorem cover_germ
    (z : OffAxisSource (G := G) ν C.chart) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ e : Model 4 → ASDGeometry.Complement G,
      ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ e z.val ∧
      e z.val = coverPoint ν C.chart z ∧
      (∀ᶠ x in 𝓝 z.val, ∀ hx : x ∈ OffAxisSource (G := G) ν C.chart,
        e x = coverPoint ν C.chart ⟨x,hx⟩) ∧
      Function.Surjective (coverTangent ν C.chart z) ∧
      ∀ v : Model 4,
        mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e z.val
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
            coverTangent ν C.chart z v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨e,hz,hpoint,hforward,hback⟩ :=
    original_complement_uniformizing_map_smooth_local_inverse G
      C.positive_order.ne' C.chart z
  have hambient : (Subtype.val ∘ e : Model 4 → Completion.Ambient d) =ᶠ[𝓝 z.val]
      ASDGeometry.uniformizingMap G ν C.chart := by
    filter_upwards [e.open_source.mem_nhds hz, C.offAxis_open.mem_nhds z.property]
      with x hx ho
    exact congrArg Subtype.val (hpoint ⟨x,ho⟩ hx)
  have hd := original_complement_cover_mfderiv_eq_native_coverTangent
    G ν C.chart z e hforward hambient
  refine ⟨e,hforward,hpoint z hz,?_,?_,hd⟩
  · filter_upwards [e.open_source.mem_nhds hz] with x hx
    exact fun ho => hpoint ⟨x,ho⟩ hx
  · have hrev : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ e.symm (e z.val) := by
      rw [hpoint z hz]
      exact hback
    obtain ⟨T,hT⟩ :=
      original_smooth_local_coordinate_mfderiv_invertible e z.val hz hforward hrev
    intro w
    let v := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val) (T.symm w)
    refine ⟨v,(hd v).symm.trans ?_⟩
    change (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e z.val)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val) (T.symm w))) = w
    rw [ContinuousLinearEquiv.symm_apply_apply,← hT]
    exact T.apply_symm_apply w

/-- Read the manifold chain rule on a model vector, keeping the input
and output points of the differential explicit. -/
private theorem compose_at_cover :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (z : OffAxisSource (G := G) ν C.chart)
      (f : ASDGeometry.Complement G → SU2Model)
      (e : Model 4 → ASDGeometry.Complement G),
    ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ f →
    ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ e z.val →
    e z.val = coverPoint ν C.chart z →
    (∀ v : Model 4,
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
          coverTangent ν C.chart z v) →
    ContDiffAt ℝ ∞ (f ∘ e) z.val ∧
    ∀ v : Model 4,
      fderiv ℝ (f ∘ e) z.val v =
        mvfderiv (𝓡 4) f (coverPoint ν C.chart z) (coverTangent ν C.chart z v) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro z f e hf he hpoint he'
  refine ⟨((hf (e z.val)).comp z.val he).contDiffAt,?_⟩
  intro v
  have hd := mvfderiv_comp_apply z.val
    ((hf (e z.val)).mdifferentiableAt (by simp))
    (he.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
  rw [mvfderiv_eq_fderiv] at hd
  simp only [ContinuousLinearMap.comp_apply] at hd
  change fderiv ℝ (f ∘ e) z.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) =
    mvfderiv (𝓡 4) f (e z.val)
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) at hd
  rw [ContinuousLinearEquiv.apply_symm_apply] at hd
  calc
    fderiv ℝ (f ∘ e) z.val v =
        mvfderiv (𝓡 4) f (e z.val)
          (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e z.val
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) := hd
    _ = mvfderiv (𝓡 4) f (e z.val) (coverTangent ν C.chart z v) :=
      congrArg (mvfderiv (𝓡 4) f (e z.val)) (he' v)
    _ = _ := congrArg (fun q : ASDGeometry.Complement G =>
      mvfderiv (𝓡 4) f q (coverTangent ν C.chart z v)) hpoint

/-- Zero outside the actual off-axis set only supplies a total function
for the Fréchet derivative. No statement at a point of the axis is used. -/
private def pull (f : ASDGeometry.Complement G → SU2Model)
    (x : Model 4) : SU2Model := by
  classical
  exact if hx : x ∈ OffAxisSource (G := G) ν C.chart then
    f (coverPoint ν C.chart ⟨x,hx⟩) else 0

private theorem pull_value (f : ASDGeometry.Complement G → SU2Model)
    (z : OffAxisSource (G := G) ν C.chart) :
    pull E C f z.val = f (coverPoint ν C.chart z) := by
  unfold pull
  exact dite_eq_left z.property

private theorem pull_jet :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ f : ASDGeometry.Complement G → SU2Model,
      ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ f →
      ∀ z : OffAxisSource (G := G) ν C.chart,
        ContDiffAt ℝ ∞ (pull E C f) z.val ∧
        ∀ v : Model 4,
          fderiv ℝ (pull E C f) z.val v =
            mvfderiv (𝓡 4) f (coverPoint ν C.chart z)
              (coverTangent ν C.chart z v) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro f hf z
  obtain ⟨e,he,hpoint,hnear,_,he'⟩ := cover_germ E C z
  have hagree : pull E C f =ᶠ[𝓝 z.val] f ∘ e := by
    filter_upwards [hnear,C.offAxis_open.mem_nhds z.property] with x hx ho
    exact (pull_value E C f ⟨x,ho⟩).trans (congrArg f (hx ho)).symm
  obtain ⟨hs,hd⟩ := compose_at_cover E C z f e hf he hpoint he'
  refine ⟨hs.congr_of_eventuallyEq hagree,?_⟩
  intro v
  rw [hagree.fderiv_eq]
  exact hd v

private theorem pull_unique (f : ASDGeometry.Complement G → SU2Model)
    (z : OffAxisSource (G := G) ν C.chart)
    (hs : ContDiffAt ℝ ∞ (pull E C f) z.val)
    (g : Model 4 → SU2Model)
    (hg : ∀ᶠ x in 𝓝 z.val, ∀ hx : x ∈ OffAxisSource (G := G) ν C.chart,
      g x = f (coverPoint ν C.chart ⟨x,hx⟩)) :
    ContDiffAt ℝ ∞ g z.val ∧ g z.val = pull E C f z.val ∧
      fderiv ℝ g z.val = fderiv ℝ (pull E C f) z.val := by
  have he : g =ᶠ[𝓝 z.val] pull E C f := by
    filter_upwards [hg,C.offAxis_open.mem_nhds z.property] with x hx ho
    exact (hx ho).trans (pull_value E C f ⟨x,ho⟩).symm
  exact ⟨hs.congr_of_eventuallyEq he,he.self_of_nhds,he.fderiv_eq⟩

/-- The outer coefficient, its actual first jet and the native connection
in that coefficient are simultaneous identities for every smooth section. -/
theorem outerSectionJetsReadTheActualOffAxisCoverTangent :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
    (C : OrbifoldChart E ν omega),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
      (a : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (A : E.NativeConnection),
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let P₀ := fun v : SU2Model => (WithLp.toLp 2 ![v 0, 0] : SU2Model)
    let D := fun v : SU2Model => Complex.I • ((2 : ℂ) • P₀ v - v)
    (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
      ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => F q (s q))) →
    (∀ (s : OriginalSection E)
      (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
      (q : ASDGeometry.Complement G),
      F q (A s q (X q)) =
        mvfderiv (𝓡 4) (fun y => F y (s y)) q (X q) +
          a q (X q) • J (F q (s q))) →
    (∀ w : SU2Model, J w = D w) ∧
    (∀ x ∈ OffAxisSource (G := G) ν C.chart, ASDGeometry.normalProjection x ≠ 0) ∧
    (∀ (s : OriginalSection E) (q : ASDGeometry.Complement G)
        (w : TangentSpace (𝓡 4) q),
      F q (A s q w) = mvfderiv (𝓡 4) (fun y => F y (s y)) q w +
        a q w • D (F q (s q))) ∧
    (∀ z : OffAxisSource (G := G) ν C.chart,
      Function.Surjective (coverTangent ν C.chart z)) ∧
    ∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∃ h : Model 4 → SU2Model,
        ContDiffOn ℝ ∞ h (OffAxisSource (G := G) ν C.chart) ∧
        ∀ z : OffAxisSource (G := G) ν C.chart,
          let q := coverPoint ν C.chart z
          h z.val = F q (s q) ∧
          (∀ v : Model 4,
            let w := coverTangent ν C.chart z v
            fderiv ℝ h z.val v = mvfderiv (𝓡 4) (fun y => F y (s y)) q w ∧
            fderiv ℝ h z.val v + a q w • D (h z.val) = F q (A s q w)) ∧
          (∀ w : TangentSpace (𝓡 4) q, ∃ v : Model 4,
            coverTangent ν C.chart z v = w ∧
            fderiv ℝ h z.val v = mvfderiv (𝓡 4) (fun y => F y (s y)) q w ∧
            fderiv ℝ h z.val v + a q w • D (h z.val) = F q (A s q w)) ∧
          ∀ g : Model 4 → SU2Model,
            (∀ᶠ x in 𝓝 z.val, ∀ hx : x ∈ OffAxisSource (G := G) ν C.chart,
              let p := coverPoint ν C.chart ⟨x,hx⟩
              g x = F p (s p)) →
            ContDiffAt ℝ ∞ g z.val ∧ g z.val = h z.val ∧
              fderiv ℝ g z.val = fderiv ℝ h z.val := by
  intro K d G E ν omega C F a A J P₀ D hF hA
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hJD : ∀ w : SU2Model, J w = D w := by
    intro w
    dsimp only [J,D,P₀]
    rw [first_projection]
  have hvector := connection_at_vector E F a A J D hJD hA
  have honto : ∀ z : OffAxisSource (G := G) ν C.chart,
      Function.Surjective (coverTangent ν C.chart z) := by
    intro z
    obtain ⟨_,_,_,_,hsurj,_⟩ := cover_germ E C z
    exact hsurj
  refine ⟨hJD,normal_nonzero E C,hvector,honto,?_⟩
  intro s hs
  let f : ASDGeometry.Complement G → SU2Model := fun q => F q (s q)
  have hf : ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ f := (hF s).mp hs
  have hjet := pull_jet E C f hf
  refine ⟨pull E C f,?_,?_⟩
  · intro x hx
    exact (hjet ⟨x,hx⟩).1.contDiffWithinAt
  · intro z q
    have hz := pull_value E C f z
    have hforward : ∀ v : Model 4,
        let w := coverTangent ν C.chart z v
        fderiv ℝ (pull E C f) z.val v = mvfderiv (𝓡 4) f q w ∧
        fderiv ℝ (pull E C f) z.val v + a q w • D (pull E C f z.val) =
          F q (A s q w) := by
      intro v w
      have hd := (hjet z).2 v
      refine ⟨hd,?_⟩
      rw [hd,hz]
      exact (hvector s q w).symm
    refine ⟨hz,hforward,?_,pull_unique E C f z (hjet z).1⟩
    intro w
    obtain ⟨v,hv⟩ := honto z w
    refine ⟨v,hv,?_⟩
    rw [← hv]
    exact hforward v

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
    (C : OrbifoldChart E ν omega),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
      (a : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (A : E.NativeConnection),
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let P₀ := fun v : SU2Model => (WithLp.toLp 2 ![v 0, 0] : SU2Model)
    let D := fun v : SU2Model => Complex.I • ((2 : ℂ) • P₀ v - v)
    (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
      ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => F q (s q))) →
    (∀ (s : OriginalSection E)
      (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
      (q : ASDGeometry.Complement G),
      F q (A s q (X q)) =
        mvfderiv (𝓡 4) (fun y => F y (s y)) q (X q) +
          a q (X q) • J (F q (s q))) →
    (∀ w : SU2Model, J w = D w) ∧
    (∀ x ∈ OffAxisSource (G := G) ν C.chart, ASDGeometry.normalProjection x ≠ 0) ∧
    (∀ (s : OriginalSection E) (q : ASDGeometry.Complement G)
        (w : TangentSpace (𝓡 4) q),
      F q (A s q w) = mvfderiv (𝓡 4) (fun y => F y (s y)) q w +
        a q w • D (F q (s q))) ∧
    (∀ z : OffAxisSource (G := G) ν C.chart,
      Function.Surjective (coverTangent ν C.chart z)) ∧
    ∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∃ h : Model 4 → SU2Model,
        ContDiffOn ℝ ∞ h (OffAxisSource (G := G) ν C.chart) ∧
        ∀ z : OffAxisSource (G := G) ν C.chart,
          let q := coverPoint ν C.chart z
          h z.val = F q (s q) ∧
          (∀ v : Model 4,
            let w := coverTangent ν C.chart z v
            fderiv ℝ h z.val v = mvfderiv (𝓡 4) (fun y => F y (s y)) q w ∧
            fderiv ℝ h z.val v + a q w • D (h z.val) = F q (A s q w)) ∧
          (∀ w : TangentSpace (𝓡 4) q, ∃ v : Model 4,
            coverTangent ν C.chart z v = w ∧
            fderiv ℝ h z.val v = mvfderiv (𝓡 4) (fun y => F y (s y)) q w ∧
            fderiv ℝ h z.val v + a q w • D (h z.val) = F q (A s q w)) ∧
          ∀ g : Model 4 → SU2Model,
            (∀ᶠ x in 𝓝 z.val, ∀ hx : x ∈ OffAxisSource (G := G) ν C.chart,
              let p := coverPoint ν C.chart ⟨x,hx⟩
              g x = F p (s p)) →
            ContDiffAt ℝ ∞ g z.val ∧ g z.val = h z.val ∧
              fderiv ℝ g z.val = fderiv ℝ h z.val := outerSectionJetsReadTheActualOffAxisCoverTangent.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOuterSectionJetsReadTheActualOffAxisCoverTangent
