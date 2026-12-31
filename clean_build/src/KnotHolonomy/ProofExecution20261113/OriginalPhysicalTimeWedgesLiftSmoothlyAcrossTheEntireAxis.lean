import KnotHolonomy.ProofExecution20261113.OriginalTheTwoSignedTimeWedgesGiveOnePhysicalCorrection
import KnotHolonomy.ProofExecution20261113.OriginalCompactEndCorrectionsVanishNearTheActualFourDimensionalAxis

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 10000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalASDDataToCoulombQuotient
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
open OriginalFiniteTimeEndCoreSumsRecoverTheirActualSmoothSpatialForms
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalTheTwoSignedTimeWedgesGiveOnePhysicalCorrection
open OriginalCompactEndCorrectionsVanishNearTheActualFourDimensionalAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalTimeWedgesLiftSmoothlyAcrossTheEntireAxis

universe u

private abbrev Form := Model 4 [⋀^Fin 2]→L[ℝ] ℝ

/- The array is indexed by ordered pairs. Its image need not be all
   arrays. A linear left inverse on the image extended to the ambient
   finite-dimensional space suffices for reconstructing smooth forms. -/
private def components : Form →ₗ[ℝ] ((Fin 2 → Fin 4) → ℝ) where
  toFun a i := a (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (i j))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private theorem components_injective : Injective components := by
  intro a b h
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext_alternating
  intro i _
  exact congrFun h i

private theorem smooth_components {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : X → Form) (s : Set X)
    (hu : ∀ i, ContDiffOn ℝ ∞ (fun z => components (u z) i) s) :
    ContDiffOn ℝ ∞ u s := by
  obtain ⟨r, hr⟩ := components.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr components_injective)
  let R : ((Fin 2 → Fin 4) → ℝ) →L[ℝ] Form :=
    ⟨r, r.continuous_of_finiteDimensional⟩
  have hc : ContDiffOn ℝ ∞ (components ∘ u) s := contDiffOn_pi.mpr hu
  have he : R ∘ (components ∘ u) = u := by
    funext z
    exact DFunLike.congr_fun hr (u z)
  exact he ▸ R.contDiff.comp_contDiffOn hc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]

/- Trivializing the scalar line leaves both the value and the domain
   unchanged. In particular the input controls the entire chart target. -/
private theorem smooth_frame
    (β : ∀ q : M, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (hβ : CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap))
    (p : M) (i : Fin 2 → Fin 4) :
    ContDiffOn ℝ ∞
      (fun z => β ((extChartAt (𝓡 4) p).symm z) (fun j => chartFrame p z (i j)))
      (extChartAt (𝓡 4) p).target := by
  exact (hβ p i).mono (fun _ hz => ⟨hz, Set.mem_univ _⟩)

private abbrev RealFieldTwo (P : Type*) [TopologicalSpace P] [ChartedSpace (Model 4) P] :=
  ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ

private def read (a : RealFieldTwo M)
    (f : Model 4 → M) (x : Model 4) : Form :=
  (a (f x)).compContinuousLinearMap ((mfderiv (𝓡 4) (𝓡 4) f x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)

private theorem read_apply (a : RealFieldTwo M)
    (f : Model 4 → M) (x : Model 4) (v : Fin 2 → Model 4) :
    read a f x v = a (f x) (fun i =>
      mfderiv (𝓡 4) (𝓡 4) f x ((NormedSpace.fromTangentSpace x).symm (v i))) := rfl

/- The base point of the tangent space varies with the germ. Transport
   the derivative and the form together before using equality of values. -/
private theorem read_germ (a : RealFieldTwo M)
    {f g : Model 4 → M} {x : Model 4} (h : f =ᶠ[𝓝 x] g) :
    read a f x = read a g x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [read_apply, read_apply, h.mfderiv_eq]
  generalize ht : mfderiv (𝓡 4) (𝓡 4) g x = T
  have he := h.eq_of_nhds
  generalize g x = q at T he ⊢
  subst q
  rfl

private theorem read_comp (a : RealFieldTwo M)
    (f : Model 4 → M) (g : Model 4 → Model 4) (x : Model 4)
    (hf : MDifferentiableAt (𝓡 4) (𝓡 4) f (g x)) (hg : DifferentiableAt ℝ g x) :
    read a (f ∘ g) x = (read a f (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [read_apply, mfderiv_comp x hf (mdifferentiableAt_iff_differentiableAt.mpr hg),
    mfderiv_eq_fderiv]
  rfl

private theorem smooth_chart_read (a : RealFieldTwo M)
    (ha : CovariantSobolev.SmoothTensor ℝ (fun q => (a q).toContinuousMultilinearMap))
    (p : M) : ContDiffOn ℝ ∞ (read a (chartAt (Model 4) p).symm)
      (extChartAt (𝓡 4) p).target := by
  apply smooth_components
  intro i
  exact smooth_frame a ha p i

/- Only scalar coefficient maps need smoothness. There is no need to
put an operator norm on a space of maps into bilinear maps. -/
private theorem scalar_smooth {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (L : A →ₗ[ℝ] ℝ) : ContDiff ℝ ∞ L := by
  let T : A →L[ℝ] ℝ := ⟨L,L.continuous_of_finiteDimensional⟩
  exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := A) (F := ℝ) T

private theorem ordered_expansion (a : Form) (x y : Model 4) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    a ![x,y] = ∑ i : Fin 4, x i * ∑ j : Fin 4, y j * a ![b i,b j] := by
  intro b
  let d : (Model 4 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (Model 4 →L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := Model 4) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L : Model 4 →L[ℝ] (Model 4 →L[ℝ] ℝ) := d.comp a.curryLeft
  have expand (g : Model 4 →L[ℝ] ℝ) (u : Model 4) :
      g u = ∑ i : Fin 4, u i * g (b i) := by
    calc
      g u = g (∑ i, b.repr u i • b i) := congrArg g (b.sum_repr u).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul]
        rfl
  have eval (u v : Model 4) : a ![u,v] = L u v := by
    change a ![u,v] = a (Matrix.vecCons u (fun _ : Fin 1 => v))
    apply congrArg a
    funext k
    fin_cases k <;> rfl
  have fst : L x y = ∑ i : Fin 4, x i * L (b i) y := expand (L.flip y) x
  refine (eval x y).trans (fst.trans (Finset.sum_congr rfl ?_))
  intro i _
  apply congrArg (fun t : ℝ => x i * t)
  refine (expand (L (b i)) y).trans (Finset.sum_congr rfl ?_)
  intro j _
  exact congrArg (fun t : ℝ => y j * t) (eval (b i) (b j)).symm

private theorem smooth_joint :
    ContDiff ℝ ∞ (fun t : Form × (Model 4 →L[ℝ] Model 4) =>
      t.1.compContinuousLinearMap t.2) := by
  let X := Form × (Model 4 →L[ℝ] Model 4)
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let _ : FiniteDimensional ℝ Form := FiniteDimensional.of_injective components components_injective
  have hfst : ContDiff ℝ ∞ (fun t : X => t.1) := contDiff_fst
  have hentry (i j : Fin 4) : ContDiff ℝ ∞ (fun t : X => t.1 ![b i,b j]) := by
    let L : Form →ₗ[ℝ] ℝ :=
      { toFun := fun a => a ![b i,b j]
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact (scalar_smooth (A := Form) L).comp hfst
  have hv (v : Model 4) : ContDiff ℝ ∞ (fun t : X => t.2 v) :=
    contDiff_snd.clm_apply contDiff_const
  have hcoord (v : Model 4) (i : Fin 4) : ContDiff ℝ ∞ (fun t : X => t.2 v i) :=
    (scalar_smooth (A := Model 4) (EuclideanSpace.projₗ i)).comp (hv v)
  apply contDiffOn_univ.mp
  apply smooth_components
  intro k
  let v := fun j : Fin 2 => b (k j)
  have h : ContDiff ℝ ∞ (fun t : X =>
      ∑ i : Fin 4, t.2 (v 0) i * ∑ j : Fin 4, t.2 (v 1) j * t.1 ![b i,b j]) := by
    apply ContDiff.sum
    intro i _
    apply (hcoord (v 0) i).mul
    apply ContDiff.sum
    intro j _
    exact (hcoord (v 1) j).mul (hentry i j)
  apply h.contDiffOn.congr
  intro t _
  have he : (fun j : Fin 2 => t.2 (v j)) = ![t.2 (v 0),t.2 (v 1)] := by
    funext j
    fin_cases j <;> rfl
  change t.1 (fun j => t.2 (v j)) = _
  rw [he]
  exact ordered_expansion t.1 _ _

private theorem smooth_pull (b : Model 4 → Form) (ψ : Model 4 → Model 4)
    (x : Model 4) (hb : ContDiffAt ℝ ∞ b (ψ x)) (hψ : ContDiffAt ℝ ∞ ψ x) :
    ContDiffAt ℝ ∞ (fun y => (b (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y)) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ ψ) x := hψ.fderiv_right (by simp)
  exact smooth_joint.contDiffAt.comp x ((hb.comp x hψ).prodMk hd)

variable [IsManifold (𝓡 4) ∞ M]

private theorem chart_smooth (p : M) (f : Model 4 → M) (x : Model 4)
    (hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x) (hp : f x ∈ (chartAt (Model 4) p).source) :
    ContDiffAt ℝ ∞ ((chartAt (Model 4) p) ∘ f) x := by
  have hc : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (chartAt (Model 4) p)
      (chartAt (Model 4) p).source := contMDiffOn_chart
  exact contMDiffAt_iff_contDiffAt.mp
    ((hc.contMDiffAt ((chartAt (Model 4) p).open_source.mem_nhds hp)).comp x hf)

omit [IsManifold (𝓡 4) ∞ M] in
private theorem native_smooth_at (a : RealFieldTwo M)
    (ha : CovariantSobolev.SmoothTensor ℝ (fun q => (a q).toContinuousMultilinearMap)) (p q : M)
    (hp : q ∈ (chartAt (Model 4) p).source) :
    ContDiffAt ℝ ∞ (read a (chartAt (Model 4) p).symm) (chartAt (Model 4) p q) := by
  apply (smooth_chart_read a ha p).contDiffAt
  rw [extChartAt_target, ModelWithCorners.range_eq_univ, inter_univ]
  exact (chartAt (Model 4) p).open_target.mem_nhds ((chartAt (Model 4) p).map_source hp)

/- Only first-order differentiability of ψ is used near x. Pointwise
   infinite differentiability at x need not hold on a fixed neighborhood. -/
private theorem chart_germ (a : RealFieldTwo M)
    (p : M) (f : Model 4 → M) (x : Model 4)
    (hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x) (hp : f x ∈ (chartAt (Model 4) p).source) :
    let ψ := (chartAt (Model 4) p) ∘ f
    let b := read a (chartAt (Model 4) p).symm
    read a f =ᶠ[𝓝 x] fun y => (b (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y) := by
  intro ψ b
  let c := chartAt (Model 4) p
  have hψ : ContDiffAt ℝ 1 ψ x := (chart_smooth p f x hf hp).of_le (by simp)
  have hs : ∀ᶠ y in 𝓝 x, f y ∈ c.source := hf.continuousAt (c.open_source.mem_nhds hp)
  have he : c.symm ∘ ψ =ᶠ[𝓝 x] f := hs.mono fun y hy => c.left_inv hy
  have hi : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target := contMDiffOn_chart_symm
  filter_upwards [he.eventuallyEq_nhds, hs, hψ.eventually (by simp)] with y hey hy hdy
  have ht : ψ y ∈ c.target := c.map_source hy
  have hd := (hi.contMDiffAt (c.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  refine (read_germ a hey).symm.trans ?_
  exact read_comp a c.symm ψ y hd (hdy.differentiableAt (by simp))

private theorem smooth_read (a : RealFieldTwo M)
    (ha : CovariantSobolev.SmoothTensor ℝ (fun q => (a q).toContinuousMultilinearMap))
    (f : Model 4 → M) (x : Model 4) (hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x) :
    ContDiffAt ℝ ∞ (read a f) x := by
  have hp := mem_chart_source (Model 4) (f x)
  have hc := chart_smooth (f x) f x hf hp
  have hb := native_smooth_at a ha (f x) (f x) hp
  exact (smooth_pull _ _ x hb hc).congr_of_eventuallyEq (chart_germ a (f x) f x hf hp)

section Cover

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/- The ambient inclusion has the identity derivative in induced charts.
   The proof uses the chart inverse only on the true open target. -/
private theorem inclusion_derivative
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (U : TopologicalSpace.Opens M) (q : U) :
    mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → M) q =
      ContinuousLinearMap.id ℝ (Model 4) := by
  have hd := (contMDiff_subtype_val (I := 𝓡 4) (n := ∞) (U := U)).mdifferentiableAt
    (x := q) (by simp)
  rw [hd.mfderiv_abuse]
  have he : writtenInExtChartAt (𝓡 4) (𝓡 4) q (Subtype.val : U → M) =ᶠ[
      𝓝 (extChartAt (𝓡 4) q q)] (id : Model 4 → Model 4) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 4) q] with x hx
    exact (extChartAt (𝓡 4) q).right_inv hx
  simpa only [ModelWithCorners.range_eq_univ, fderivWithin_univ, fderiv_id]
    using (he.fderiv_eq (𝕜 := ℝ))

private theorem inclusion_inverse (q : ASDGeometry.Complement G) (v : Model 4) :
    ASDGeometry.inclusionDerivativeInverse G q v = v := by
  let _ := G.ambientCharts
  have h : mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q =
      ContinuousLinearMap.id ℝ (Model 4) := inclusion_derivative G.complementOpen q
  simp only [ASDGeometry.inclusionDerivativeInverse, h]
  exact congrArg (fun T : Model 4 →L[ℝ] Model 4 => T v)
    (ContinuousLinearMap.inverse_id (R := ℝ) (M := Model 4))

/- A germ in the ambient space suffices to recover both smoothness
   and the derivative of a map into the complement. -/
private theorem ambient_germ (G : Completion.Geometry d) :
    letI := G.ambientCharts
    ∀ (g : Model 4 → Completion.Ambient d)
      (f : Model 4 → ASDGeometry.Complement G) (x : Model 4),
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ g x →
      (fun y => (f y).val) =ᶠ[𝓝 x] g →
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x ∧
      mfderiv (𝓡 4) (𝓡 4) f x = mfderiv (𝓡 4) (𝓡 4) g x := by
  let _ := G.ambientCharts
  intro g f x hg he
  let ι : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  have hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x :=
    (ContMDiffAt.subtypeVal_comp_iff (I := 𝓡 4) (I' := 𝓡 4)
      G.complementOpen f x).mp (hg.congr_of_eventuallyEq he)
  have hi : MDifferentiableAt (𝓡 4) (𝓡 4) ι (f x) :=
    (contMDiff_subtype_val (I := 𝓡 4) (n := ∞) (U := G.complementOpen)).mdifferentiableAt
      (x := f x) (by simp)
  have hv : mfderiv (𝓡 4) (𝓡 4) ι (f x) = ContinuousLinearMap.id ℝ (Model 4) :=
    inclusion_derivative G.complementOpen (f x)
  have hc := mfderiv_comp x hi (hf.mdifferentiableAt (by simp))
  rw [hv] at hc
  exact ⟨hf, hc.symm.trans (he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4))⟩

/- The radius-preserving normal cover is needed only away from the axis.
   If its argument is zero the two final coordinates vanish, placing the
   image on the surface and contradicting membership in the complement. -/
private theorem nonzero_normal (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (z : ASDAdjoint.OffAxisSource ν C) : ASDGeometry.normalProjection z.val ≠ 0 := by
  intro hz
  apply z.property.2
  apply (C.surface_iff _ z.property.1).mpr
  have h0 : NormalCone.coverMap ν 0 = 0 := by simp [NormalCone.coverMap]
  simp only [ASDGeometry.normalUniformizingCoordinates, hz, h0, map_zero, add_zero]
  simp [ASDGeometry.tangentialProjection, EuclideanSpace.basisFun_apply]

private def lifted (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (B : RealFieldTwo (ASDGeometry.Complement G)) (z : Model 4) : Form := by
  classical
  exact if h : z ∈ ASDAdjoint.OffAxisSource ν C then
    (B (ASDAdjoint.coverPoint ν C ⟨z,h⟩)).compContinuousLinearMap
      (ASDAdjoint.coverTangent ν C ⟨z,h⟩)
  else 0

private theorem lifted_off (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (B : RealFieldTwo (ASDGeometry.Complement G)) (y : ASDAdjoint.OffAxisSource ν C) :
    lifted ν C B y.val = (B (ASDAdjoint.coverPoint ν C y)).compContinuousLinearMap
      (ASDAdjoint.coverTangent ν C y) := by
  unfold lifted
  rw [dite_eq_left y.property]

private theorem lifted_zero (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (B : RealFieldTwo (ASDGeometry.Complement G)) (z : Model 4)
    (h : ∀ hz : z ∈ ASDAdjoint.OffAxisSource ν C, B (ASDAdjoint.coverPoint ν C ⟨z,hz⟩) = 0) :
    lifted ν C B z = 0 := by
  unfold lifted
  split
  next hz =>
    apply ContinuousAlternatingMap.ext
    intro v
    exact congrArg (fun a : Form => a (fun i => ASDAdjoint.coverTangent ν C ⟨z,hz⟩ (v i)))
      (h hz)
  next => rfl

/- The ambient chart is smooth off the surface. An arbitrary extension
into the complement is used only on an open set where it agrees with
the chart, so its values elsewhere cannot affect the derivative. -/
private theorem smooth_off (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (B : RealFieldTwo (ASDGeometry.Complement G))
    (hs : CovariantSobolev.SmoothTensor ℝ (fun q => (B q).toContinuousMultilinearMap))
    (z : ASDAdjoint.OffAxisSource ν C) :
    ContDiffAt ℝ ∞ (lifted ν C B) z.val := by
  classical
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let U := ASDGeometry.uniformizingSource G ν C
  let F := ASDGeometry.uniformizingMap G ν C
  let W := ASDAdjoint.OffAxisSource ν C
  have hc : ContinuousOn F U := C.chart.continuousOn.comp
    (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn (fun _ hx => hx)
  have ho : IsOpen W :=
    hc.isOpen_inter_preimage (ASDGeometry.uniformizingSource_isOpen G ν C)
      G.complementOpen.isOpen
  let g := fun x : Model 4 => if hx : x ∈ W then ASDAdjoint.coverPoint ν C ⟨x,hx⟩
    else ASDAdjoint.coverPoint ν C z
  have hg (x : Model 4) (hx : x ∈ W) : g x = ASDAdjoint.coverPoint ν C ⟨x,hx⟩ :=
    dite_eq_left hx
  have hdiff (x : Model 4) (hx : x ∈ W) :
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ g x ∧
      mfderiv (𝓡 4) (𝓡 4) g x = mfderiv (𝓡 4) (𝓡 4) F x := by
    have ha : ContMDiffAt (𝓡 4) (𝓡 4) ∞ F x :=
      ASDGeometry.uniformizingMap_contMDiffAt G ν C hx.1 (nonzero_normal ν C ⟨x,hx⟩)
    apply ambient_germ G F g x ha
    filter_upwards [ho.mem_nhds hx] with y hy
    exact congrArg Subtype.val (hg y hy)
  apply (smooth_read B hs g z.val (hdiff z.val z.property).1).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds z.property] with y hy
  let p : ASDAdjoint.OffAxisSource ν C := ⟨y,hy⟩
  refine (lifted_off ν C B p).trans ?_
  apply ContinuousAlternatingMap.ext
  intro v
  rw [read_apply, (hdiff y hy).2]
  change B (ASDAdjoint.coverPoint ν C p) (fun j => ASDAdjoint.coverTangent ν C p (v j)) =
    B (g y) (fun j => mfderiv (𝓡 4) (𝓡 4) F y ((NormedSpace.fromTangentSpace y).symm (v j)))
  rw [hg y hy]
  apply congrArg (fun a : Fin 2 → Model 4 => B (ASDAdjoint.coverPoint ν C p) a)
  funext j
  exact inclusion_inverse (ASDAdjoint.coverPoint ν C p)
    (ASDGeometry.uniformizingDerivative G ν C y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (v j)))

private theorem smooth_lift (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (B : RealFieldTwo (ASDGeometry.Complement G))
    (hs : CovariantSobolev.SmoothTensor ℝ (fun q => (B q).toContinuousMultilinearMap))
    (E : Set (Completion.Ambient d))
    (hE : ∀ q, B q ≠ 0 → q.val ∈ E)
    (hsep : Disjoint E (range (Completion.surfaceMap d))) :
    let U := ASDGeometry.uniformizingSource G ν C
    let F := ASDGeometry.uniformizingMap G ν C
    let O := U ∩ F ⁻¹' Eᶜ
    IsOpen O →
    (∀ z ∈ O, ∀ᶠ y in 𝓝 z, lifted ν C B y = 0) ∧ ContDiffOn ℝ ∞ (lifted ν C B) U := by
  intro U F O ho
  have hz (z : Model 4) (h : z ∈ O) : ∀ᶠ y in 𝓝 z, lifted ν C B y = 0 := by
    filter_upwards [ho.mem_nhds h] with y hy
    apply lifted_zero
    intro hw
    by_contra hn
    exact hy.2 (hE _ hn)
  refine ⟨hz,?_⟩
  intro z hu
  apply ContDiffAt.contDiffWithinAt
  by_cases h : F z ∈ range (Completion.surfaceMap d)
  · have hm : z ∈ O := ⟨hu,fun he => Set.disjoint_left.mp hsep he h⟩
    exact (contDiffAt_const (c := (0 : Form))).congr_of_eventuallyEq (hz z hm)
  exact smooth_off ν C B hs ⟨z,hu,h⟩

end Cover

theorem physical_time_wedges_lift_smoothly_across_the_entire_axis :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (hn : (ν : ℝ) ≠ 0) (m : Bool → ℕ)
    (b : ∀ e : Bool, Fin (m e) → Core (ASDGeometry.endKnot (K := K) e) ν hn)
    (_hb : ∀ e i, IsCompact (closure {q | (b e i).val q ≠ 0}))
    (w : ∀ e, Fin (m e) → ℝ → ℝ),
    (∀ e i, ContDiff ℝ ∞ (w e i) ∧ HasCompactSupport (w e i) ∧ tsupport (w e i) ⊆ Ioi 1) →
    ∀ χ' : ℝ → ℝ, ContDiff ℝ ∞ χ' →
    (∀ t ≤ (5 : ℝ) / 4, χ' t = 0) → (∀ t ≥ (7 : ℝ) / 4, χ' t = 0) →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (c : ∀ e, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
      (frame : ∀ e, ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ e, SameSignedEndFrame S e (c e) (frame e)) →
    let H := actualCompletedHeight disk
    let A := fun (e : Bool) (t : ℝ) (q : EndBase K e) => ∑ i, w e i t • (b e i).val q
    let V := fun (e : Bool) (a : NativeEndCylinder K e)
        (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      let p : UnitS3 × Completion.PositiveTime :=
        (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) e) p
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    let D := fun e => (Subtype.val : EndBase K e → UnitS3) ''
      (⋃ i, closure {q | (b e i).val q ≠ 0})
    let T := {p : Completion.PositiveTime | 5 / 4 ≤ p.val ∧ p.val ≤ 7 / 4}
    let E := ⋃ e, ASDGeometry.openEndMap (d := disk) e '' (D e ×ˢ T)
    ∃ (B : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
      (lift : Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
      CovariantSobolev.SmoothTensor ℝ (fun q => (B q).toContinuousMultilinearMap) ∧
      (∀ q : P, B q ≠ 0 → q.val ∈ E ∧ H q.val ∈ Ioo (5 / 4 : ℝ) (7 / 4)) ∧
      (∀ q : P, q ∈ nativeCore G ∨ H q.val < 5 / 4 ∨ 7 / 4 < H q.val →
        ∀ᶠ p in 𝓝 q, B p = 0) ∧
      (∀ τ : Completion.Ambient disk → ℝ,
        (∀ e p, τ (ASDGeometry.openEndMap (d := disk) e p) = p.2.val) →
        ∀ q : P, 7 / 4 ≤ τ q.val → B q = 0) ∧
      (∀ τ : Completion.Ambient disk → ℝ, Continuous τ →
        (∀ e p, τ (ASDGeometry.openEndMap (d := disk) e p) = p.2.val) →
        ∀ q : P, τ q.val < 5 / 4 ∨ 7 / 4 < τ q.val → ∀ᶠ p in 𝓝 q, B p = 0) ∧
      (∀ (e : Bool) (a : NativeEndCylinder K e),
        let q := (c e a).val
        let f := frame e (c e a)
        let Y := patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 a.1
        (∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
          B q ![V e a v s,V e a u r] =
            -χ' a.2.val * (s * A e a.2.val a.1 u - r * A e a.2.val a.1 v)) ∧
        (∀ i : Fin 3, B q ![f 0,f i.succ] =
          -χ' a.2.val * (ASDGeometry.endTimeSign e * A e a.2.val a.1 (Y i))) ∧
        (∀ i j : Fin 3, B q ![f i.succ,f j.succ] = 0) ∧
        ∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
          B q ![V e a v s,V e a u r] = ∑ i, (-χ' a.2.val * w e i a.2.val) *
            (s * (b e i).val a.1 u - r * (b e i).val a.1 v)) ∧
      IsCompact E ∧ Disjoint E (range (Completion.surfaceMap disk)) ∧
      (let J := (Subtype.val : P → Completion.Ambient disk) '' {q | B q ≠ 0}
       closure J ⊆ E ∧ IsCompact (closure J) ∧
         Disjoint (closure J) (range (Completion.surfaceMap disk))) ∧
      (∀ q : P, q.val ∉ E → ∀ᶠ p in 𝓝 q, B p = 0) ∧
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource G ν C
        let F := ASDGeometry.uniformizingMap G ν C
        let O := U ∩ F ⁻¹' Eᶜ
        ContDiffOn ℝ ∞ (lift s) U ∧
        (∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
          lift s y.val v = B (ASDAdjoint.coverPoint ν C y)
            (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
        IsOpen O ∧ (∀ z ∈ O, ∀ᶠ y in 𝓝 z, lift s y = 0) ∧
        (∀ z ∈ U, ASDGeometry.normalProjection z = 0 →
          z ∈ O ∧ lift s z = 0 ∧ ∀ᶠ y in 𝓝 z, lift s y = 0) ∧
        (∀ z ∈ U, 7 / 4 < H (F z) → lift s z = 0) ∧
        ∀ τ : Completion.Ambient disk → ℝ,
          (∀ e p, τ (ASDGeometry.openEndMap (d := disk) e p) = p.2.val) →
          ∀ z ∈ U, 7 / 4 ≤ τ (F z) → lift s z = 0 := by
  intro K disk ν omega S hG hn m b hb w hw χ' hχ hl hr G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro c frame hf H A V D T E
  obtain ⟨R,_,_,_,hs,hactive,hnear,hlate,hgerm,hrows⟩ :=
    the_two_signed_time_wedges_give_one_physical_correction S hG hn m b hb w hw χ' hχ hl hr c frame hf
  let B := fun q : P => R false q + R true q
  obtain ⟨_,hc,hsep,hop,_,hchart,_⟩ :=
    compact_end_corrections_vanish_near_the_actual_four_dimensional_axis S hG hn m b hb
  have hE (q : P) (hq : B q ≠ 0) : q.val ∈ E := (hactive q hq).1
  let L := fun s : Completion.Surface disk => lifted ν (S.atlas.charts s).chart B
  refine ⟨B,L,hs,hactive,hnear,hlate,hgerm,hrows,hc,hsep,?_,?_,?_⟩
  · intro J
    have hcl : closure J ⊆ E := by
      apply closure_minimal _ hc.isClosed
      rintro _ ⟨q,hq,rfl⟩
      exact hE q hq
    exact ⟨hcl,hc.of_isClosed_subset isClosed_closure hcl,hsep.mono_left hcl⟩
  · intro q hq
    have hv : Continuous (Subtype.val : P → Completion.Ambient disk) := continuous_subtype_val
    filter_upwards [(hop.preimage hv).mem_nhds hq] with p hp
    by_contra hnz
    exact hp (hE p hnz)
  intro s C U F O
  obtain ⟨ho,_,haxis,_⟩ := hchart s
  obtain ⟨hz,hsmooth⟩ := smooth_lift ν C B hs E hE hsep ho
  have htime (τ : Completion.Ambient disk → ℝ)
      (hτ : ∀ e p, τ (ASDGeometry.openEndMap (d := disk) e p) = p.2.val)
      (z : Model 4) (_hz : z ∈ U) (ht : 7 / 4 ≤ τ (F z)) : L s z = 0 := by
    apply lifted_zero
    intro hy
    exact hlate τ hτ (ASDAdjoint.coverPoint ν C ⟨z,hy⟩) ht
  refine ⟨hsmooth,?_,ho,hz,?_,?_,htime⟩
  · intro y v
    exact congrArg (fun a : Form => a v) (lifted_off ν C B y)
  · intro z hu ha
    have hm := haxis z hu ha
    exact ⟨hm,(hz z hm).self_of_nhds,hz z hm⟩
  · intro z hu ht
    exact htime H (fun e p => actualCompletedHeight_openEnd disk e p) z hu ht.le

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (hn : (ν : ℝ) ≠ 0) (m : Bool → ℕ)
    (b : ∀ e : Bool, Fin (m e) → Core (ASDGeometry.endKnot (K := K) e) ν hn)
    (_hb : ∀ e i, IsCompact (closure {q | (b e i).val q ≠ 0}))
    (w : ∀ e, Fin (m e) → ℝ → ℝ),
    (∀ e i, ContDiff ℝ ∞ (w e i) ∧ HasCompactSupport (w e i) ∧ tsupport (w e i) ⊆ Ioi 1) →
    ∀ χ' : ℝ → ℝ, ContDiff ℝ ∞ χ' →
    (∀ t ≤ (5 : ℝ) / 4, χ' t = 0) → (∀ t ≥ (7 : ℝ) / 4, χ' t = 0) →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (c : ∀ e, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
      (frame : ∀ e, ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ e, SameSignedEndFrame S e (c e) (frame e)) →
    let H := actualCompletedHeight disk
    let A := fun (e : Bool) (t : ℝ) (q : EndBase K e) => ∑ i, w e i t • (b e i).val q
    let V := fun (e : Bool) (a : NativeEndCylinder K e)
        (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      let p : UnitS3 × Completion.PositiveTime :=
        (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) e) p
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    let D := fun e => (Subtype.val : EndBase K e → UnitS3) ''
      (⋃ i, closure {q | (b e i).val q ≠ 0})
    let T := {p : Completion.PositiveTime | 5 / 4 ≤ p.val ∧ p.val ≤ 7 / 4}
    let E := ⋃ e, ASDGeometry.openEndMap (d := disk) e '' (D e ×ˢ T)
    ∃ (B : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
      (lift : Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
      CovariantSobolev.SmoothTensor ℝ (fun q => (B q).toContinuousMultilinearMap) ∧
      (∀ q : P, B q ≠ 0 → q.val ∈ E ∧ H q.val ∈ Ioo (5 / 4 : ℝ) (7 / 4)) ∧
      (∀ q : P, q ∈ nativeCore G ∨ H q.val < 5 / 4 ∨ 7 / 4 < H q.val →
        ∀ᶠ p in 𝓝 q, B p = 0) ∧
      (∀ τ : Completion.Ambient disk → ℝ,
        (∀ e p, τ (ASDGeometry.openEndMap (d := disk) e p) = p.2.val) →
        ∀ q : P, 7 / 4 ≤ τ q.val → B q = 0) ∧
      (∀ τ : Completion.Ambient disk → ℝ, Continuous τ →
        (∀ e p, τ (ASDGeometry.openEndMap (d := disk) e p) = p.2.val) →
        ∀ q : P, τ q.val < 5 / 4 ∨ 7 / 4 < τ q.val → ∀ᶠ p in 𝓝 q, B p = 0) ∧
      (∀ (e : Bool) (a : NativeEndCylinder K e),
        let q := (c e a).val
        let f := frame e (c e a)
        let Y := patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 a.1
        (∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
          B q ![V e a v s,V e a u r] =
            -χ' a.2.val * (s * A e a.2.val a.1 u - r * A e a.2.val a.1 v)) ∧
        (∀ i : Fin 3, B q ![f 0,f i.succ] =
          -χ' a.2.val * (ASDGeometry.endTimeSign e * A e a.2.val a.1 (Y i))) ∧
        (∀ i j : Fin 3, B q ![f i.succ,f j.succ] = 0) ∧
        ∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
          B q ![V e a v s,V e a u r] = ∑ i, (-χ' a.2.val * w e i a.2.val) *
            (s * (b e i).val a.1 u - r * (b e i).val a.1 v)) ∧
      IsCompact E ∧ Disjoint E (range (Completion.surfaceMap disk)) ∧
      (let J := (Subtype.val : P → Completion.Ambient disk) '' {q | B q ≠ 0}
       closure J ⊆ E ∧ IsCompact (closure J) ∧
         Disjoint (closure J) (range (Completion.surfaceMap disk))) ∧
      (∀ q : P, q.val ∉ E → ∀ᶠ p in 𝓝 q, B p = 0) ∧
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource G ν C
        let F := ASDGeometry.uniformizingMap G ν C
        let O := U ∩ F ⁻¹' Eᶜ
        ContDiffOn ℝ ∞ (lift s) U ∧
        (∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
          lift s y.val v = B (ASDAdjoint.coverPoint ν C y)
            (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
        IsOpen O ∧ (∀ z ∈ O, ∀ᶠ y in 𝓝 z, lift s y = 0) ∧
        (∀ z ∈ U, ASDGeometry.normalProjection z = 0 →
          z ∈ O ∧ lift s z = 0 ∧ ∀ᶠ y in 𝓝 z, lift s y = 0) ∧
        (∀ z ∈ U, 7 / 4 < H (F z) → lift s z = 0) ∧
        ∀ τ : Completion.Ambient disk → ℝ,
          (∀ e p, τ (ASDGeometry.openEndMap (d := disk) e p) = p.2.val) →
          ∀ z ∈ U, 7 / 4 ≤ τ (F z) → lift s z = 0 := physical_time_wedges_lift_smoothly_across_the_entire_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalTimeWedgesLiftSmoothlyAcrossTheEntireAxis
