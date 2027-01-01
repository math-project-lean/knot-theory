import P026FoundationGG30

/-! The actual first tensor derivative for P026. The original model tensor
operator includes the original Levi-Civita term in every covariant slot.
Its retained readback is the same original native adjoint derivative on the
same original physical tangent vectors. The cap coefficient is literal zero;
the tangent connection is still retained when the tensor rank is positive. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Connection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open FloerObjects ASDAdjoint ASDSectors ASDGeometry EndpointIndexContracts CovariantSobolev
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020
open NativeModelCovariantTensor NativeModelTensorCoefficients NativeNormalCoverCovariantTensor
open NativeNormalCoverLeviCivita NativeCovariantCalculus
open NativeWeakCurvatureConstruction
open Geometry.GG26CanonicalFibre

universe u v

theorem localDerivative_eq_coverDirection
    (A : NativeCoverCoefficientCurvature.CoverCoefficients)
    (s : Model 4 → AdjointModel) (z w : Model 4) :
    localDerivative A s z w = NativeCoverCartanCalculus.coverDirection A s w z := rfl

abbrev LocalTensor (p : ℕ) (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) W

/-- The actual d+A operator with the same metric's Levi-Civita correction
in all higher covariant slots. -/
def tensorDerivative {p : ℕ} {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : SmoothMetric (n := 4) (Model 4)) (A : LocalCoefficients W) (s : LocalTensor p W) :
    LocalTensor (p+1) W :=
  actualModelCovariantTensor g A s

theorem tensorDerivative_smooth {p : ℕ} {W : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : SmoothMetric (n := 4) (Model 4)) (A : LocalCoefficients W) (s : LocalTensor p W)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ A U) (hs : ContDiffOn ℝ ∞ s U) :
    ContDiffOn ℝ ∞ (tensorDerivative g A s) U :=
  actualModelCovariantTensor_contDiffOn g A s U hU hA hs

/-- Exact coefficient formula, including every original Levi-Civita slot. -/
theorem tensorDerivative_basis {p : ℕ} {W : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : SmoothMetric (n := 4) (Model 4)) (A : LocalCoefficients W) (s : LocalTensor p W)
    (z : Model 4) (index : Fin (p+1) → Fin 4) :
    tensorDerivative g A s z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) =
      (fderiv ℝ s z (EuclideanSpace.basisFun (Fin 4) ℝ (index 0)))
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j.succ)) +
      A z (EuclideanSpace.basisFun (Fin 4) ℝ (index 0))
        (s z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j.succ))) -
      ∑ slot : Fin p, ∑ l : Fin 4,
        christoffel g 0 z l (index 0) (index slot.succ) •
          s z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ
            (Function.update (fun k => index k.succ) slot l j)) :=
  actualModelCovariantTensor_basis g A s z index

/-- Apply the fixed actual fibre coordinates without changing any tangent
slot. This also handles the canonical universe lift of retained fibres. -/
def tensorCoordinates {p : ℕ} {V : Type u} {W : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) V) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) W :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap T

theorem tensorCoordinates_apply {p : ℕ} {V : Type u} {W : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) V)
    (w : Fin p → Model 4) : tensorCoordinates e T w = e (T w) := rfl

theorem tensorDerivative_conjugate {p : ℕ} {V : Type u} {W : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : SmoothMetric (n := 4) (Model 4)) (e : V ≃ₗᵢ[ℝ] W)
    (A : LocalCoefficients W) (s : LocalTensor p V)
    (z : Model 4) (hs : DifferentiableAt ℝ s z) :
    tensorCoordinates e (tensorDerivative g (conjugateCoefficients e A) s z) =
      tensorDerivative g A (fun y => tensorCoordinates e (s y)) z := by
  let C := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin p => Model 4) V W e.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := (C.hasFDerivAt.comp z hs.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => tensorCoordinates e (s y)) z = C.comp (fderiv ℝ s z) at hd
  have hdv (w : Model 4) (v : Fin p → Model 4) :
      (fderiv ℝ (fun y => tensorCoordinates e (s y)) z w) v =
        e ((fderiv ℝ s z w) v) := by
    rw [hd]
    rfl
  apply actualModelTensor_ext_basis
  intro index
  rw [tensorCoordinates_apply, tensorDerivative_basis, tensorDerivative_basis, hdv]
  simp only [tensorCoordinates_apply, map_sub, map_add, map_sum, map_smul,
    conjugateCoefficients_apply, e.apply_symm_apply]

theorem tensorDerivative_zeroCoefficient_basis {p : ℕ} {W : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : SmoothMetric (n := 4) (Model 4)) (s : LocalTensor p W)
    (z : Model 4) (index : Fin (p+1) → Fin 4) :
    tensorDerivative g (0 : LocalCoefficients W) s z
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) =
      (fderiv ℝ s z (EuclideanSpace.basisFun (Fin 4) ℝ (index 0)))
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j.succ)) -
      ∑ slot : Fin p, ∑ l : Fin 4,
        christoffel g 0 z l (index 0) (index slot.succ) •
          s z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ
            (Function.update (fun k => index k.succ) slot l j)) := by
  rw [tensorDerivative_basis]
  simp

theorem tensorDerivative_add {p : ℕ} {W : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : SmoothMetric (n := 4) (Model 4)) (A : LocalCoefficients W) (s t : LocalTensor p W)
    (z : Model 4) (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z) :
    tensorDerivative g A (s+t) z = tensorDerivative g A s z + tensorDerivative g A t z := by
  apply actualModelTensor_ext_basis
  intro index
  rw [add_apply, tensorDerivative_basis,
    tensorDerivative_basis, tensorDerivative_basis, fderiv_add hs ht]
  simp only [Pi.add_apply, add_apply,
    add_apply, map_add, smul_add, Finset.sum_add_distrib]
  abel

theorem tensorDerivative_const_smul {p : ℕ} {W : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : SmoothMetric (n := 4) (Model 4)) (A : LocalCoefficients W) (s : LocalTensor p W)
    (c : ℝ) (z : Model 4) (hs : DifferentiableAt ℝ s z) :
    tensorDerivative g A (c • s) z = c • tensorDerivative g A s z := by
  apply actualModelTensor_ext_basis
  intro index
  rw [smul_apply, tensorDerivative_basis,
    tensorDerivative_basis, fderiv_const_smul hs]
  simp only [Pi.smul_apply, smul_apply,
    smul_apply, map_smul, smul_sub, smul_add, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro slot _
  apply Finset.sum_congr rfl
  intro l _
  exact smul_comm _ _ _

def scalarLeibnizTerm {p : ℕ} {W : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (phi : Model 4 → ℝ) (s : LocalTensor p W) (z : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) W :=
  ((fderiv ℝ phi z).smulRight (s z)).uncurryLeft

theorem tensorDerivative_leibniz {p : ℕ} {W : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : SmoothMetric (n := 4) (Model 4)) (A : LocalCoefficients W)
    (phi : Model 4 → ℝ) (s : LocalTensor p W) (z : Model 4)
    (hphi : DifferentiableAt ℝ phi z) (hs : DifferentiableAt ℝ s z) :
    tensorDerivative g A (fun y => phi y • s y) z =
      scalarLeibnizTerm phi s z + phi z • tensorDerivative g A s z := by
  apply actualModelTensor_ext_basis
  intro index
  rw [add_apply, smul_apply,
    tensorDerivative_basis, tensorDerivative_basis, fderiv_fun_smul hphi hs]
  change _ = (fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ (index 0))) •
    s z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j.succ)) + _
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, add_apply,
    smul_apply, map_smul, smul_sub, smul_add, Finset.smul_sum]
  have hsums :
      (∑ slot : Fin p, ∑ l : Fin 4,
        christoffel g 0 z l (index 0) (index slot.succ) •
          (phi z • s z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ
            (Function.update (fun k => index k.succ) slot l j)))) =
      ∑ slot : Fin p, ∑ l : Fin 4,
        phi z • (christoffel g 0 z l (index 0) (index slot.succ) •
          s z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ
            (Function.update (fun k => index k.succ) slot l j))) := by
    apply Finset.sum_congr rfl
    intro slot _
    apply Finset.sum_congr rfl
    intro l _
    exact smul_comm _ _ _
  rw [hsums]
  abel

/-- Chain and product rules in the actual arrow convention. The connection
identity is consumed from GG30, and the section identity is the compatibility
condition defining a section. Both use the derivative of the same base map. -/
theorem localDerivative_arrow
    {W : Type v} {W' : Type u}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (Ai : LocalCoefficients W) (Aj : LocalCoefficients W')
    (f : Model 4 → Model 4) (E : Model 4 → W →L[ℝ] W')
    (s : Model 4 → W) (t : Model 4 → W') (z w : Model 4)
    (hf : DifferentiableAt ℝ f z) (hE : DifferentiableAt ℝ E z)
    (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t (f z))
    (hsection : (fun y => t (f y)) =ᶠ[𝓝 z] (fun y => E y (s y)))
    (hconnection : ∀ a : W,
      Aj (f z) (fderiv ℝ f z w) (E z a) =
        E z (Ai z w a) - fderiv ℝ E z w a) :
    localDerivative Aj t (f z) (fderiv ℝ f z w) =
      E z (localDerivative Ai s z w) := by
  have hderiv := congrArg (fun L : Model 4 →L[ℝ] W' => L w)
    hsection.fderiv_eq
  change (fderiv ℝ (t ∘ f) z) w = _ at hderiv
  rw [fderiv_comp z ht hf, fderiv_clm_apply hE hs] at hderiv
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply] at hderiv
  have hvalue := hsection.self_of_nhds
  change t (f z) = E z (s z) at hvalue
  unfold localDerivative
  rw [hvalue, hconnection, hderiv, map_add]
  abel

theorem localDerivative_metric
    {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (A : LocalCoefficients W) (s t : Model 4 → W) (z w : Model 4)
    (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z)
    (hA : ∀ a b : W, inner ℝ (A z w a) b + inner ℝ a (A z w b) = 0) :
    fderiv ℝ (fun y => inner ℝ (s y) (t y)) z w =
      inner ℝ (localDerivative A s z w) (t z) +
      inner ℝ (s z) (localDerivative A t z w) := by
  rw [fderiv_inner_apply ℝ hs ht]
  simp only [localDerivative, inner_add_left, inner_add_right]
  have h := hA (s z) (t z)
  linarith

theorem localDerivative_bilinear
    {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : LocalCoefficients W) (C : W →L[ℝ] W →L[ℝ] W)
    (s t : Model 4 → W) (z w : Model 4)
    (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z)
    (hA : ∀ a b : W, A z w (C a b) = C (A z w a) b + C a (A z w b)) :
    localDerivative A (fun y => C (s y) (t y)) z w =
      C (localDerivative A s z w) (t z) + C (s z) (localDerivative A t z w) := by
  have hd := congrArg (fun L : Model 4 →L[ℝ] W => L w)
    (((C.hasFDerivAt.comp z hs.hasFDerivAt).clm_apply ht.hasFDerivAt).fderiv)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_apply] at hd
  change fderiv ℝ (fun y => C (s y) (t y)) z w =
    C (s z) (fderiv ℝ t z w) + C (fderiv ℝ s z w) (t z) at hd
  unfold localDerivative
  dsimp only
  rw [hd, hA]
  simp only [map_add, add_apply]
  abel

section Retained
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n p : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- The original true-base derivative in every tensor slot, with the original
physical Levi-Civita connection. No alternate ambient reference appears. -/
theorem retainedTensorDerivative_actual
    (surface : Completion.Surface d.disk) (q₀ : Complement S.completion)
    (T : CovariantTensor S.bundle p) (s : LocalTensor p AdjointModel)
    (hs : ContDiffOn ℝ ∞ s
      (uniformizingSource S.completion n (S.atlas.charts surface).chart))
    (hread : ∀ (z : OffAxisSource (G := S.completion) n (S.atlas.charts surface).chart)
      (v : Fin p → Model 4), s z.val v = (S.atlas.charts surface).fiberIsometry z
        (T (coverPoint n (S.atlas.charts surface).chart z)
          (fun j => coverTangent n (S.atlas.charts surface).chart z (v j))))
    (hT : SmoothTensor AdjointModel T)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts surface).chart)
    (v : Fin (p+1) → Model 4) :
    tensorDerivative (actualAtlasCoverSmoothMetric S hS surface)
      (retainedCoefficients x d S hS surface) s z.val v =
    (S.atlas.charts surface).fiberIsometry z
      (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
        (coverPoint n (S.atlas.charts surface).chart z)
        (fun j => coverTangent n (S.atlas.charts surface).chart z (v j))) :=
  actualReferenceCoverCovariantTensor_eq S hS surface q₀ T s hs hread hT z v

theorem retainedDerivative_metric (surface : Completion.Surface d.disk)
    (s t : Model 4 → AdjointModel) (z w : Model 4)
    (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts surface).chart)
    (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z) :
    fderiv ℝ (fun y => inner ℝ (s y) (t y)) z w =
      inner ℝ (localDerivative (retainedCoefficients x d S hS surface) s z w) (t z) +
      inner ℝ (s z) (localDerivative (retainedCoefficients x d S hS surface) t z w) :=
  localDerivative_metric _ s t z w hs ht
    (retainedCoefficients_metric x d S hS surface z hz w)

theorem retainedDerivative_lie (surface : Completion.Surface d.disk)
    (s t : Model 4 → AdjointModel) (z w : Model 4)
    (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts surface).chart)
    (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z) :
    localDerivative (retainedCoefficients x d S hS surface)
      (fun y => actualCommutator SU2Model (s y) (t y)) z w =
      actualCommutator SU2Model
        (localDerivative (retainedCoefficients x d S hS surface) s z w) (t z) +
      actualCommutator SU2Model (s z)
        (localDerivative (retainedCoefficients x d S hS surface) t z w) :=
  localDerivative_bilinear _ (commutatorContinuous SU2Model) s t z w hs ht
    (retainedCoefficients_lie x d S hS surface z hz w)

/-- Preservation under the actual original retained overlap for arbitrary
compatible local fields. The connection equation is supplied by the proved
original B construction, including at an axis point. -/
theorem retainedDerivative_transition (surface target : Completion.Surface d.disk)
    (F : OrbifoldTransition S.bundle (S.atlas.charts surface) (S.atlas.charts target))
    (s t : Model 4 → AdjointModel) (z w : Model 4)
    (hz : z ∈ F.change.source)
    (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t (F.change z))
    (hfield : ∀ y ∈ F.change.source, t (F.change y) = F.linear y (s y)) :
    localDerivative (retainedCoefficients x d S hS target) t (F.change z)
        (fderiv ℝ F.change z w) =
      F.linear z (localDerivative (retainedCoefficients x d S hS surface) s z w) := by
  apply localDerivative_arrow (retainedCoefficients x d S hS surface)
    (retainedCoefficients x d S hS target) F.change
    (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap) s t z w
  · exact (F.smooth.contDiffAt (F.change.open_source.mem_nhds hz)).differentiableAt (by simp)
  · exact (F.linear_smooth.contDiffAt (F.change.open_source.mem_nhds hz)).differentiableAt (by simp)
  · exact hs
  · exact ht
  · filter_upwards [F.change.open_source.mem_nhds hz] with y hy
    exact hfield y hy
  · exact retainedCoefficients_transition x d S hS surface target F z hz w

/-- Direct original physical-section caller of the same retained arrow,
with no separately supplied overlap equation for the section or connection. -/
theorem retainedNativeArrow_actual (surface target : Completion.Surface d.disk)
    (F : OrbifoldTransition S.bundle (S.atlas.charts surface) (S.atlas.charts target))
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts surface).chart)
    (hz : z.val ∈ F.change.source) (w : Model 4) :
    localDerivative (retainedCoefficients x d S hS target)
      (localLift S.bundle (S.atlas.charts target) T) (F.change z.val)
      (fderiv ℝ F.change z.val w) =
      F.linear z.val (localDerivative (retainedCoefficients x d S hS surface)
        (localLift S.bundle (S.atlas.charts surface) T) z.val w) :=
  P026ReferenceArrow.nativeDirection_transition S surface target F hS T hT z hz w

/-- Actual finite-deck preservation for every compatible smooth local field,
including points on the original branch axis. -/
theorem retainedDerivative_deck (surface : Completion.Surface d.disk) (k : ℤ)
    (s : Model 4 → AdjointModel)
    (hs : ContDiffOn ℝ ∞ s
      (uniformizingSource S.completion n (S.atlas.charts surface).chart))
    (hdeck : ∀ z ∈ uniformizingSource S.completion n (S.atlas.charts surface).chart,
      s (deckCoordinates n k z) = (S.atlas.charts surface).isotropy k (s z))
    (z w : Model 4)
    (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts surface).chart) :
    localDerivative (retainedCoefficients x d S hS surface) s (deckCoordinates n k z)
        (Geometry.GG17.deckCoordinateCLM n k w) =
      (S.atlas.charts surface).isotropy k
        (localDerivative (retainedCoefficients x d S hS surface) s z w) := by
  let I := ((S.atlas.charts surface).isotropy k).toContinuousLinearEquiv.toContinuousLinearMap
  have he : s ∘ deckCoordinates n k =ᶠ[𝓝 z] I ∘ s := by
    filter_upwards [(S.atlas.charts surface).uniformizing_open.mem_nhds hz] with y hy
    exact hdeck y hy
  have hsz := (hs.contDiffAt ((S.atlas.charts surface).uniformizing_open.mem_nhds hz)).differentiableAt (by simp)
  have hdsource := (S.atlas.charts surface).deck_source k z hz
  have hsd := (hs.contDiffAt ((S.atlas.charts surface).uniformizing_open.mem_nhds hdsource)).differentiableAt (by simp)
  have hd1 := hsd.hasFDerivAt.comp z (Geometry.GG17.deckCoordinate_hasFDerivAt n k z)
  have hd2 := I.hasFDerivAt.comp z hsz.hasFDerivAt
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [hd1.fderiv, hd2.fderiv] at hd
  have hvalue := congrArg (fun L : Model 4 →L[ℝ] AdjointModel => L w) hd
  change fderiv ℝ s (deckCoordinates n k z) (Geometry.GG17.deckCoordinateCLM n k w) =
    (S.atlas.charts surface).isotropy k (fderiv ℝ s z w) at hvalue
  unfold localDerivative
  rw [hvalue, hdeck z hz,
    retainedCoefficients_deck x d S hS surface k z hz w (s z), map_add]

open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG06.Rescue809

/-- The exact normalized retained coefficient acts on the derivative of the
same original coordinate pullback. Both evaluation point and every tangent
direction use the chosen original 950 gauge. -/
theorem retained809Derivative_actual (surface : Completion.Surface d.disk)
    (bp : retained949Domain x d n S surface)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z w : Model 4) :
    let Q := (retained950NativeGauge (retained984Weight x d n S surface bp.val)).symm
    ∀ hz : Q z ∈ OffAxisSource (G := S.completion) n (S.atlas.charts surface).chart,
    localDerivative (retained809Coefficients x d S hS surface bp)
      (localLift S.bundle (S.atlas.charts surface) T ∘ Q) z w =
      (S.atlas.charts surface).fiberIsometry ⟨Q z, hz⟩
        (S.nativeAdjoint.val T (coverPoint n (S.atlas.charts surface).chart ⟨Q z, hz⟩)
          (coverTangent n (S.atlas.charts surface).chart ⟨Q z, hz⟩ (Q w))) := by
  intro Q hz
  have hs := (Geometry.GG13CoverLift.actual_localLift_smoothAt S surface T hT
    ⟨Q z, hz⟩).differentiableAt (by simp)
  exact (localDerivative_pullback (retainedCoefficients x d S hS surface) Q
    (localLift S.bundle (S.atlas.charts surface) T) z w hs).trans
      (retainedDerivative_actual x d S hS surface T hT ⟨Q z, hz⟩ (Q w))

end Retained

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Connection
