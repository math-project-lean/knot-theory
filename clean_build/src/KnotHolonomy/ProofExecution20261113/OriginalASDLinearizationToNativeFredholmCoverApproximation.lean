import KnotHolonomy.FullContracts20261013.ASDSetup

import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm

import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix

import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect

import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasFredholmAssembly

import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

import KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization

import KnotHolonomy.ProofExecution20261113.OriginalAxisASDWeakAdjointDomain

import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing

import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedCarrierEquivalences

import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel

import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay

import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Topology.Constructions

import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness



import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmCoverMetric

noncomputable section

open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 4500000

set_option debug.skipKernelTC false



namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm



universe u v



/-!

Actual constructions for corrected contract r2. The previous contract's

obstruction candidates remain preserved in temp/LAST_LOCAL_CANDIDATE.lean.

The required public ASD theorem is still under construction.

-/



section FullCoverCutoffTests

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]



/-- A cutoff need only be smooth near the support of the test. Its behavior

on the deleted axis is handled by the test being zero in a neighborhood. -/

theorem full_cover_cutoff_times_supported_test

    (S : Set (Model 4)) (c : Model 4 → ℝ)

    (hc : ∀ x ∈ S, ContDiffAt ℝ ∞ c x)

    (φ : Model 4 → F) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)

    (hφS : tsupport φ ⊆ S) :

    ContDiff ℝ ∞ (fun x => c x • φ x) ∧

      HasCompactSupport (fun x => c x • φ x) ∧

      tsupport (fun x => c x • φ x) ⊆ tsupport φ ∧

      ∀ x : Model 4,

        fderiv ℝ (fun y => c y • φ y) x =

          c x • fderiv ℝ φ x + (fderiv ℝ c x).smulRight (φ x) := by

  have hs : tsupport (fun x => c x • φ x) ⊆ tsupport φ := tsupport_smul_subset_right c φ

  refine ⟨?_, hφc.of_isClosed_subset (isClosed_tsupport _) hs, hs, ?_⟩

  · rw [contDiff_iff_contDiffAt]

    intro x

    by_cases hx : x ∈ tsupport φ

    · exact (hc x (hφS hx)).smul hφ.contDiffAt

    · have heq : (fun y => c y • φ y) =ᶠ[𝓝 x] fun _ => (0 : F) := by

        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy

        simp only [image_eq_zero_of_notMem_tsupport hy, smul_zero]

      exact contDiffAt_const.congr_of_eventuallyEq heq

  · intro x

    by_cases hx : x ∈ tsupport φ

    · exact fderiv_fun_smul ((hc x (hφS hx)).differentiableAt (by simp))

        ((hφ.differentiable (by simp)) x)

    · have hp : x ∉ tsupport (fun y => c y • φ y) := fun hp => hx (hs hp)

      rw [fderiv_of_notMem_tsupport ℝ hp, fderiv_of_notMem_tsupport ℝ hx,

        image_eq_zero_of_notMem_tsupport hx]

      simp



end FullCoverCutoffTests



section FullCoverWeakCutoff

abbrev FullCoverMatrix := EuclideanSpace ℂ (Fin 2 × Fin 2)



/-- The literal deleted-axis test identity used by the whole-axis parent,

with the original Euclidean coordinate directions. -/

def fullCoverDeletedWeakGradient (S : Set (Model 4))

    (u : Model 4 → FullCoverMatrix) (g : Fin 4 → Model 4 → FullCoverMatrix) : Prop :=

  ∀ (i : Fin 4) (φ : Model 4 → FullCoverMatrix),

    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →

    Integrable (fun x => inner ℂ (φ x) (g i x)) (volume : Measure (Model 4)) ∧

    Integrable (fun x => inner ℂ (fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 4) ℝ i)) (u x)) volume ∧

    (∫ x, inner ℂ (φ x) (g i x)) =

      -(∫ x, inner ℂ (fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 4) ℝ i)) (u x))



private theorem original_cover_integrable_inner_of_memLp

    {f g : Model 4 → FullCoverMatrix}

    (hf : MemLp f 2 (volume : Measure (Model 4))) (hg : MemLp g 2 volume) :

    Integrable (fun x => inner ℂ (f x) (g x)) volume := by

  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_

  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy

  change inner ℂ ((hf.toLp f) x) ((hg.toLp g) x) = _

  rw [hx, hy]



/-- L-infinity cutoff data and smoothness only where tests live suffice for

the exact weak product rule. In particular the cutoff may meet the axis. -/

theorem full_cover_deleted_weak_gradient_cutoff

    (S : Set (Model 4)) (c : Model 4 → ℝ)

    (hc : ∀ x ∈ S, ContDiffAt ℝ ∞ c x)

    (hctop : MemLp c ⊤ (volume : Measure (Model 4)))

    (hdctop : ∀ i : Fin 4, MemLp

      (fun x => fderiv ℝ c x (EuclideanSpace.basisFun (Fin 4) ℝ i)) ⊤ volume)

    (u : Model 4 → FullCoverMatrix) (g : Fin 4 → Model 4 → FullCoverMatrix)

    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)

    (hw : fullCoverDeletedWeakGradient S u g) :

    let uc := fun x => c x • u x

    let gc := fun (i : Fin 4) x => c x • g i x +

      fderiv ℝ c x (EuclideanSpace.basisFun (Fin 4) ℝ i) • u x

    MemLp uc 2 volume ∧ (∀ i, MemLp (gc i) 2 volume) ∧

      Function.support uc ⊆ tsupport c ∧

      (∀ i, Function.support (gc i) ⊆ tsupport c) ∧

      fullCoverDeletedWeakGradient S uc gc := by

  dsimp only

  let uc := fun x => c x • u x

  let gc := fun (i : Fin 4) x => c x • g i x +

    fderiv ℝ c x (EuclideanSpace.basisFun (Fin 4) ℝ i) • u x

  have huc : MemLp uc 2 volume := hctop.smul hu

  have hgc (i : Fin 4) : MemLp (gc i) 2 volume :=

    (hctop.smul (hg i)).add ((hdctop i).smul hu)

  refine ⟨huc, hgc, ?_, ?_, ?_⟩

  · intro x hx

    by_contra hnot

    exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])

  · intro i x hx

    by_contra hnot

    exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot,

      fderiv_of_notMem_tsupport ℝ hnot])

  · intro i φ hφ hφc hφS

    let e := EuclideanSpace.basisFun (Fin 4) ℝ i

    let ψ := fun x => c x • φ x

    obtain ⟨hψs, hψc, hψsupp, hprod⟩ :=

      full_cover_cutoff_times_supported_test S c hc φ hφ hφc hφS

    have htest := hw i ψ hψs hψc (hψsupp.trans hφS)

    have hbase := hw i φ hφ hφc hφS

    have hφLp : MemLp φ 2 (volume : Measure (Model 4)) :=

      hφ.continuous.memLp_of_hasCompactSupport hφc

    have hIb : Integrable (fun x => inner ℂ (fderiv ℝ c x e • φ x) (u x)) volume :=

      original_cover_integrable_inner_of_memLp ((hdctop i).smul hφLp) hu

    have hcb : Integrable (fun x => c x • inner ℂ (fderiv ℝ φ x e) (u x)) volume :=

      memLp_one_iff_integrable.mp (hctop.smul (memLp_one_iff_integrable.mpr hbase.2.1))

    have hRfun : (fun x => inner ℂ (fderiv ℝ φ x e) (uc x)) =

        fun x => c x • inner ℂ (fderiv ℝ φ x e) (u x) := by

      funext x

      exact inner_smul_right_eq_smul _ _ _

    have hIntR : Integrable (fun x => inner ℂ (fderiv ℝ φ x e) (uc x)) volume := by

      rw [hRfun]

      exact hcb

    have hLfun : (fun x => inner ℂ (φ x) (gc i x)) =

        fun x => inner ℂ (ψ x) (g i x) + inner ℂ (fderiv ℝ c x e • φ x) (u x) := by

      funext x

      simp only [gc, ψ, e, inner_add_right, inner_smul_left_eq_smul, inner_smul_right_eq_smul]

    have hIntL : Integrable (fun x => inner ℂ (φ x) (gc i x)) volume := by

      rw [hLfun]

      exact htest.1.add hIb

    have hRψfun : (fun x => inner ℂ (fderiv ℝ ψ x e) (u x)) =

        fun x => inner ℂ (fderiv ℝ φ x e) (uc x) +

          inner ℂ (fderiv ℝ c x e • φ x) (u x) := by

      funext x

      have hp : fderiv ℝ ψ x e = c x • fderiv ℝ φ x e + fderiv ℝ c x e • φ x :=

        congrArg (fun L : Model 4 →L[ℝ] FullCoverMatrix => L e) (hprod x)

      rw [hp]

      simp only [uc, inner_add_left, inner_smul_left_eq_smul, inner_smul_right_eq_smul]

    have heq := htest.2.2

    rw [hRψfun, integral_add hIntR hIb] at heq

    refine ⟨hIntL, hIntR, ?_⟩

    rw [hLfun, integral_add htest.1 hIb, heq]

    abel



/-- This is the actual scalar cutoff from the original normal cover, with

its L2 product data, compact supports and exact deleted-axis weak gradient. -/

theorem actual_coordinate_cutoff_preserves_deleted_weak_gradient

    (n : ℕ) (f : Model 4 → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)

    (S : Set (Model 4)) (hS : S ⊆ {z | ASDGeometry.normalProjection z ≠ 0})

    (u : Model 4 → FullCoverMatrix) (g : Fin 4 → Model 4 → FullCoverMatrix)

    (hu : MemLp u 2 (volume : Measure (Model 4))) (hg : ∀ i, MemLp (g i) 2 volume)

    (hw : fullCoverDeletedWeakGradient S u g) :

    let c := fun z => f (ASDGeometry.normalUniformizingCoordinates n z)

    let uc := fun x => c x • u x

    let gc := fun (i : Fin 4) x => c x • g i x +

      fderiv ℝ c x (EuclideanSpace.basisFun (Fin 4) ℝ i) • u x

    MemLp uc 2 volume ∧ (∀ i, MemLp (gc i) 2 volume) ∧

      Function.support uc ⊆ tsupport c ∧

      (∀ i, Function.support (gc i) ⊆ tsupport c) ∧

      HasCompactSupport uc ∧ (∀ i, HasCompactSupport (gc i)) ∧

      fullCoverDeletedWeakGradient S uc gc := by

  dsimp only

  let c := fun z => f (ASDGeometry.normalUniformizingCoordinates n z)

  obtain ⟨_, _, _, _, hctop, _, _⟩ :=

    actual_coordinate_cutoff_pullback_is_memLp_with_bounded_derivative n f hf hfc

  obtain ⟨C, _, hsmooth, hbound⟩ :=

    actual_coordinate_cutoff_pullback_has_bounded_derivative n f hf hfc

  have hcs := actual_coordinate_cutoff_pullback_has_compact_support n f hfc

  have hdctop (i : Fin 4) : MemLp

      (fun x => fderiv ℝ c x (EuclideanSpace.basisFun (Fin 4) ℝ i)) ⊤ volume := by

    apply memLp_top_of_bound

      (measurable_fderiv_apply_const ℝ c (EuclideanSpace.basisFun (Fin 4) ℝ i)).aestronglyMeasurable (C : ℝ)

    apply Eventually.of_forall

    intro x

    calc

      _ ≤ ‖fderiv ℝ c x‖ * ‖EuclideanSpace.basisFun (Fin 4) ℝ i‖ :=

        (fderiv ℝ c x).le_opNorm _

      _ ≤ (C : ℝ) := by

        rw [(EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one, mul_one]

        exact hbound x

  obtain ⟨huc, hgc, hsuc, hsgc, hwc⟩ := full_cover_deleted_weak_gradient_cutoff S c

    (fun x hx => hsmooth x (hS hx)) hctop hdctop u g hu hg hw

  exact ⟨huc, hgc, hsuc, hsgc, hcs.mono' hsuc, (fun i => hcs.mono' (hsgc i)), hwc⟩



/-- Apply the actual full-axis density parent after the constructed cutoff.

Only its Sobolev approximation conclusion is used here; this is not a native

ASD operator realization. All coordinate maps and the deleted plane are fixed. -/

theorem actual_coordinate_cutoff_has_deleted_axis_smooth_approximants

    (n : ℕ) (V : Set (Model 4)) (hV : IsOpen V)

    (f : Model 4 → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)

    (hfV : tsupport f ⊆ V)

    (ρ : Model 4 → ℝ) (hρm : Measurable ρ)

    (hρc : ContinuousOn ρ (ASDGeometry.normalUniformizingCoordinates n ⁻¹' V))

    (hρp : ∀ x ∈ ASDGeometry.normalUniformizingCoordinates n ⁻¹' V, 0 < ρ x)

    (u : Model 4 → FullCoverMatrix) (g : Fin 4 → Model 4 → FullCoverMatrix)

    (hu : MemLp u 2 (volume : Measure (Model 4))) (hg : ∀ i, MemLp (g i) 2 volume)

    (hw : fullCoverDeletedWeakGradient

      ((ASDGeometry.normalUniformizingCoordinates n ⁻¹' V) \ {z | ASDGeometry.normalProjection z = 0}) u g) :

    let U := ASDGeometry.normalUniformizingCoordinates n ⁻¹' V

    let c := fun z => f (ASDGeometry.normalUniformizingCoordinates n z)

    let μ := ((volume : Measure (Model 4)).withDensity fun x => ENNReal.ofReal (ρ x)).restrict U

    let uc := fun x => c x • u x

    let gc := fun (i : Fin 4) x => c x • g i x +

      fderiv ℝ c x (EuclideanSpace.basisFun (Fin 4) ℝ i) • u x

    ∃ (L : Set (Model 4)) (ψ : ℕ → Model 4 → FullCoverMatrix),

      IsCompact L ∧ tsupport c ⊆ L ∧ L ⊆ U ∧

      μ {z | ASDGeometry.normalProjection z = 0} = 0 ∧

      MemLp uc 2 μ ∧ (∀ i, MemLp (gc i) 2 μ) ∧

      (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j) ∧

        tsupport (ψ j) ⊆ L ∧

        tsupport (ψ j) ⊆ U \ {z | ASDGeometry.normalProjection z = 0} ∧

        MemLp (ψ j) 2 μ ∧

        ∀ i : Fin 4, MemLp

          (fun x => fderiv ℝ (ψ j) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 μ) ∧

      Tendsto (fun j => eLpNorm (fun x => ψ j x - uc x) 2 μ) atTop (𝓝 0) ∧

      ∀ i : Fin 4, Tendsto (fun j => eLpNorm

        (fun x => fderiv ℝ (ψ j) x (EuclideanSpace.basisFun (Fin 4) ℝ i) - gc i x) 2 μ)

        atTop (𝓝 0) := by

  dsimp only

  let U := ASDGeometry.normalUniformizingCoordinates n ⁻¹' V

  let Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}

  let c := fun z => f (ASDGeometry.normalUniformizingCoordinates n z)

  let uc := fun x => c x • u x

  let gc := fun (i : Fin 4) x => c x • g i x +

    fderiv ℝ c x (EuclideanSpace.basisFun (Fin 4) ℝ i) • u x

  have hU : IsOpen U := hV.preimage (ASDGeometry.normalUniformizingCoordinates_continuous n)

  have hcs : HasCompactSupport c := actual_coordinate_cutoff_pullback_has_compact_support n f hfc

  have hsupport : tsupport c ⊆ ASDGeometry.normalUniformizingCoordinates n ⁻¹' tsupport f := by

    apply closure_minimal ?_ ((isClosed_tsupport f).preimage

      (ASDGeometry.normalUniformizingCoordinates_continuous n))

    intro x hx

    exact subset_closure hx

  have hcU : tsupport c ⊆ U := hsupport.trans (preimage_mono hfV)

  obtain ⟨huc, hgc, hsuc, hsgc, _, _, hwc⟩ :=

    actual_coordinate_cutoff_preserves_deleted_weak_gradient n f hf hfc (U \ Z)

      (fun x hx => hx.2) u g hu hg hw

  obtain ⟨L, ψ, hL, hKL, hLU, haxis, hucμ, hgcμ, _, hψ, hv, hd, _⟩ :=

    OriginalAxisASDWeakAdjointDomain.compact_maximal_first_weak_graph_has_deleted_axis_smooth_core

      actualFullCoverSplit U ρ hU hρm hρc hρp (tsupport c) hcs hcU uc gc hsuc hsgc huc hgc

      (by

        intro i φ hφ hφc hφsupp

        have hs : tsupport φ ⊆ U \ Z := by

          simpa only [Z, actual_full_cover_split_normal_zero_iff] using hφsupp

        simpa only [S4StereographicMetric.basis, gc, uc, c, EuclideanSpace.basisFun_apply] using

          hwc i φ hφ hφc hs)

      (fun (_ : Fin 4) (_ : Model 4) => (0 : FullCoverMatrix →L[ℝ] FullCoverMatrix))

      (fun _ : Model 4 => (0 : FullCoverMatrix →L[ℝ] FullCoverMatrix))

      (fun _ => continuousOn_const) continuousOn_const

  refine ⟨L, ψ, hL, hKL, hLU, ?_, hucμ, hgcμ, ?_, hv, ?_⟩

  · simpa only [actual_full_cover_split_normal_zero_iff] using haxis

  · intro j

    obtain ⟨hs, hc, hsupL, hsupU, hLp, hdLp, _⟩ := hψ j

    refine ⟨hs, hc, hsupL, ?_, hLp, ?_⟩

    · simpa only [actual_full_cover_split_normal_zero_iff] using hsupU

    · intro i

      simpa only [S4StereographicMetric.basis, EuclideanSpace.basisFun_apply] using hdLp i

  · intro i

    simpa only [S4StereographicMetric.basis, gc, c, U, EuclideanSpace.basisFun_apply] using hd i



end FullCoverWeakCutoff



run_cmd recordBoundary "ACTUAL_FULL_COVER_DELETED_WEAK_CUTOFF_END"



section ActualAdjointMatrixProjection



set_option backward.isDefEq.respectTransparency false



/-- Literal entries of the actual trace-Hilbert adjoint endomorphism, in the

same complex matrix carrier used by the full-axis density theorem. -/

def originalAdjointMatrixReadLinear : ASDAdjoint.AdjointModel →ₗ[ℝ] FullCoverMatrix where

  toFun a := WithLp.toLp 2 (fun ij => ASDAdjoint.modelMatrix a ij.1 ij.2)

  map_add' a b := by ext ij; rfl

  map_smul' r a := by ext ij; rfl



theorem original_adjoint_matrix_read_injective : Function.Injective originalAdjointMatrixReadLinear := by

  intro a b h

  apply Subtype.ext

  change ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model a =

    ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model b

  apply ContinuousLinearMap.coe_injective

  apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext

  intro j

  ext i

  exact congrArg (fun w : FullCoverMatrix => w (i, j)) h



def originalAdjointMatrixRead : ASDAdjoint.AdjointModel →L[ℝ] FullCoverMatrix :=

  originalAdjointMatrixReadLinear.toContinuousLinearMap



/-- A bounded real linear projection back to the actual adjoint model. The

left inverse fixes every original matrix value; no max-norm su(2) adapter or

independently chosen physical fiber is used. -/

def originalAdjointMatrixReturn : FullCoverMatrix →L[ℝ] ASDAdjoint.AdjointModel :=

  originalAdjointMatrixReadLinear.leftInverse.toContinuousLinearMap



theorem original_adjoint_matrix_return_read (a : ASDAdjoint.AdjointModel) :

    originalAdjointMatrixReturn (originalAdjointMatrixRead a) = a :=

  LinearMap.leftInverse_apply_of_inj

    (LinearMap.ker_eq_bot.mpr original_adjoint_matrix_read_injective) a



theorem original_adjoint_matrix_read_entries (a : ASDAdjoint.AdjointModel) (i j : Fin 2) :

    originalAdjointMatrixRead a (i, j) = ASDAdjoint.modelMatrix a i j := rfl



private theorem original_adjoint_return_tendsto_eLpNorm_zero

    (μ : Measure (Model 4)) (f : ℕ → Model 4 → FullCoverMatrix)

    (hf : ∀ j, AEStronglyMeasurable (f j) μ)

    (ht : Tendsto (fun j => eLpNorm (f j) 2 μ) atTop (𝓝 0)) :

    Tendsto (fun j => eLpNorm (fun x => originalAdjointMatrixReturn (f j x)) 2 μ)

      atTop (𝓝 0) := by

  have hb (j : ℕ) :

      eLpNorm (fun x => originalAdjointMatrixReturn (f j x)) 2 μ ≤

        ENNReal.ofReal ‖originalAdjointMatrixReturn‖ * eLpNorm (f j) 2 μ :=

    eLpNorm_le_mul_eLpNorm_of_ae_le_mul

      (originalAdjointMatrixReturn.continuous.comp_aestronglyMeasurable (hf j))

      (Eventually.of_forall fun x => originalAdjointMatrixReturn.le_opNorm (f j x)) 2

  have hupper : Tendsto

      (fun j => ENNReal.ofReal ‖originalAdjointMatrixReturn‖ * eLpNorm (f j) 2 μ)

      atTop (𝓝 0) := by

    simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht

      (Or.inr ENNReal.ofReal_ne_top)

  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper

    (fun _ => zero_le) hb



/-- The smooth approximants return to the actual traceless skew-Hermitian

trace-Hilbert subspace. All four derivatives converge to the same original

adjoint-valued gradients, and support can only shrink. -/

theorem original_adjoint_range_preserves_smooth_first_jet_approximation

    (μ : Measure (Model 4))

    (u : Model 4 → ASDAdjoint.AdjointModel)

    (g : Fin 4 → Model 4 → ASDAdjoint.AdjointModel)

    (ψ : ℕ → Model 4 → FullCoverMatrix)

    (hu : MemLp (fun x => originalAdjointMatrixRead (u x)) 2 μ)

    (hg : ∀ i, MemLp (fun x => originalAdjointMatrixRead (g i x)) 2 μ)

    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j) ∧

      MemLp (ψ j) 2 μ ∧ ∀ i : Fin 4, MemLp

        (fun x => fderiv ℝ (ψ j) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 μ)

    (hv : Tendsto (fun j => eLpNorm

      (fun x => ψ j x - originalAdjointMatrixRead (u x)) 2 μ) atTop (𝓝 0))

    (hd : ∀ i : Fin 4, Tendsto (fun j => eLpNorm

      (fun x => fderiv ℝ (ψ j) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -

        originalAdjointMatrixRead (g i x)) 2 μ) atTop (𝓝 0)) :

    let θ := fun j x => originalAdjointMatrixReturn (ψ j x)

    (∀ j, ContDiff ℝ ∞ (θ j) ∧ HasCompactSupport (θ j) ∧

      tsupport (θ j) ⊆ tsupport (ψ j) ∧ MemLp (θ j) 2 μ ∧

      ∀ i : Fin 4, MemLp

        (fun x => fderiv ℝ (θ j) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 μ) ∧

    Tendsto (fun j => eLpNorm (fun x => θ j x - u x) 2 μ) atTop (𝓝 0) ∧

    ∀ i : Fin 4, Tendsto (fun j => eLpNorm

      (fun x => fderiv ℝ (θ j) x (EuclideanSpace.basisFun (Fin 4) ℝ i) - g i x) 2 μ)

      atTop (𝓝 0) := by

  dsimp only

  have hderiv (j : ℕ) (x : Model 4) :

      fderiv ℝ (fun y => originalAdjointMatrixReturn (ψ j y)) x =

        originalAdjointMatrixReturn.comp (fderiv ℝ (ψ j) x) := by

    exact (originalAdjointMatrixReturn.hasFDerivAt.comp x

      (((hψ j).1.differentiable (by simp) x).hasFDerivAt)).fderiv

  refine ⟨?_, ?_, ?_⟩

  · intro j

    refine ⟨originalAdjointMatrixReturn.contDiff.comp (hψ j).1,

      (hψ j).2.1.comp_left (map_zero originalAdjointMatrixReturn),

      tsupport_comp_subset (map_zero originalAdjointMatrixReturn) (ψ j),

      originalAdjointMatrixReturn.comp_memLp' (hψ j).2.2.1, ?_⟩

    intro i

    simpa only [hderiv, ContinuousLinearMap.comp_apply, Function.comp_def] using

      originalAdjointMatrixReturn.comp_memLp' ((hψ j).2.2.2 i)

  · have h := original_adjoint_return_tendsto_eLpNorm_zero μ

      (fun j x => ψ j x - originalAdjointMatrixRead (u x))

      (fun j => (hψ j).2.2.1.aestronglyMeasurable.sub hu.aestronglyMeasurable) hv

    simpa only [map_sub, original_adjoint_matrix_return_read] using h

  · intro i

    have h := original_adjoint_return_tendsto_eLpNorm_zero μ

      (fun j x => fderiv ℝ (ψ j) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -

        originalAdjointMatrixRead (g i x))

      (fun j => ((hψ j).2.2.2 i).aestronglyMeasurable.sub (hg i).aestronglyMeasurable)

      (hd i)

    simpa only [hderiv, ContinuousLinearMap.comp_apply, map_sub,

      original_adjoint_matrix_return_read] using h





/-- The actual original coordinate cutoff now has smooth approximants valued

in the original adjoint model, in the same supplied weighted full-cover measure.

Finite deck averaging and native covariant-jet transport are separate steps. -/

theorem actual_coordinate_cutoff_has_adjoint_smooth_approximants

    (n : ℕ) (V : Set (Model 4)) (hV : IsOpen V)

    (f : Model 4 → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)

    (hfV : tsupport f ⊆ V)

    (ρ : Model 4 → ℝ) (hρm : Measurable ρ)

    (hρc : ContinuousOn ρ (ASDGeometry.normalUniformizingCoordinates n ⁻¹' V))

    (hρp : ∀ x ∈ ASDGeometry.normalUniformizingCoordinates n ⁻¹' V, 0 < ρ x)

    (u : Model 4 → ASDAdjoint.AdjointModel)

    (g : Fin 4 → Model 4 → ASDAdjoint.AdjointModel)

    (hu : MemLp u 2 (volume : Measure (Model 4))) (hg : ∀ i, MemLp (g i) 2 volume)

    (hw : fullCoverDeletedWeakGradient

      ((ASDGeometry.normalUniformizingCoordinates n ⁻¹' V) \ {z | ASDGeometry.normalProjection z = 0})

      (fun x => originalAdjointMatrixRead (u x))

      (fun i x => originalAdjointMatrixRead (g i x))) :

    let U := ASDGeometry.normalUniformizingCoordinates n ⁻¹' V

    let c := fun z => f (ASDGeometry.normalUniformizingCoordinates n z)

    let μ := ((volume : Measure (Model 4)).withDensity fun x => ENNReal.ofReal (ρ x)).restrict U

    let uc := fun x => c x • u x

    let gc := fun (i : Fin 4) x => c x • g i x +

      fderiv ℝ c x (EuclideanSpace.basisFun (Fin 4) ℝ i) • u x

    ∃ (L : Set (Model 4)) (θ : ℕ → Model 4 → ASDAdjoint.AdjointModel),

      IsCompact L ∧ tsupport c ⊆ L ∧ L ⊆ U ∧

      μ {z | ASDGeometry.normalProjection z = 0} = 0 ∧

      MemLp uc 2 μ ∧ (∀ i, MemLp (gc i) 2 μ) ∧

      (∀ j, ContDiff ℝ ∞ (θ j) ∧ HasCompactSupport (θ j) ∧

        tsupport (θ j) ⊆ L ∧

        tsupport (θ j) ⊆ U \ {z | ASDGeometry.normalProjection z = 0} ∧

        MemLp (θ j) 2 μ ∧ ∀ i : Fin 4, MemLp

          (fun x => fderiv ℝ (θ j) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 μ) ∧

      Tendsto (fun j => eLpNorm (fun x => θ j x - uc x) 2 μ) atTop (𝓝 0) ∧

      ∀ i : Fin 4, Tendsto (fun j => eLpNorm

        (fun x => fderiv ℝ (θ j) x (EuclideanSpace.basisFun (Fin 4) ℝ i) - gc i x) 2 μ)

        atTop (𝓝 0) := by

  dsimp only

  let U := ASDGeometry.normalUniformizingCoordinates n ⁻¹' V

  let c := fun z => f (ASDGeometry.normalUniformizingCoordinates n z)

  let μ := ((volume : Measure (Model 4)).withDensity fun x => ENNReal.ofReal (ρ x)).restrict U

  let uc := fun x => c x • u x

  let gc := fun (i : Fin 4) x => c x • g i x +

    fderiv ℝ c x (EuclideanSpace.basisFun (Fin 4) ℝ i) • u x

  let um := fun x => originalAdjointMatrixRead (u x)

  let gm := fun i x => originalAdjointMatrixRead (g i x)

  obtain ⟨L, ψ, hL, hKL, hLU, haxis, hucμ, hgcμ, hψ, hv, hd⟩ :=

    actual_coordinate_cutoff_has_deleted_axis_smooth_approximants n V hV f hf hfc hfV

      ρ hρm hρc hρp um gm (originalAdjointMatrixRead.comp_memLp' hu)

      (fun i => originalAdjointMatrixRead.comp_memLp' (hg i)) hw

  have huRead : MemLp (fun x => originalAdjointMatrixRead (uc x)) 2 μ := by

    simpa only [uc, um, c, map_smul] using hucμ

  have hgRead (i : Fin 4) : MemLp (fun x => originalAdjointMatrixRead (gc i x)) 2 μ := by

    simpa only [gc, um, gm, c, map_add, map_smul] using hgcμ i

  obtain ⟨hθ, hθv, hθd⟩ :=

    original_adjoint_range_preserves_smooth_first_jet_approximation μ uc gc ψ huRead hgRead

      (by

        intro j

        obtain ⟨hS, hC, _, _, hLp, hdLp⟩ := hψ j

        exact ⟨hS, hC, hLp, hdLp⟩)

      (by simpa only [uc, um, c, map_smul] using hv)

      (by

        intro i

        simpa only [gc, um, gm, c, map_add, map_smul] using hd i)

  refine ⟨L, (fun j x => originalAdjointMatrixReturn (ψ j x)),

    hL, hKL, hLU, haxis, ?_, ?_, ?_, hθv, hθd⟩

  · simpa only [Function.comp_def, original_adjoint_matrix_return_read] using

      originalAdjointMatrixReturn.comp_memLp' huRead

  · intro i

    simpa only [Function.comp_def, original_adjoint_matrix_return_read] using

      originalAdjointMatrixReturn.comp_memLp' (hgRead i)

  · intro j

    obtain ⟨hS, hC, hsub, hLp, hdLp⟩ := hθ j

    obtain ⟨_, _, hsupL, hsupU, _, _⟩ := hψ j

    exact ⟨hS, hC, hsub.trans hsupL, hsub.trans hsupU, hLp, hdLp⟩





end ActualAdjointMatrixProjection



run_cmd recordBoundary "ACTUAL_ADJOINT_MATRIX_LEFT_INVERSE_END"



section SpectralBoundary

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]



/-- A positive weight may resonate with an eigenvalue. At resonance there

cannot be the shifted spatial lower bound required by the end parent. -/

theorem resonance_excludes_positive_shifted_lower_bound

    (T : E →L[ℝ] E) (delta kappa : ℝ) (hkappa : 0 < kappa)

    (u : E) (hu : u ≠ 0) (heigen : T u = delta • u) :

    ¬ kappa * ‖u‖ ≤ ‖T u - delta • u‖ := by

  rw [heigen, sub_self, norm_zero]

  exact not_le_of_gt (mul_pos hkappa (norm_pos_iff.mpr hu))



/-- The same resonance forbids a spatial left inverse, independently of any

chosen inverse construction. This is a boundary check, not an ASD countermodel. -/

theorem resonance_excludes_shifted_spatial_left_inverse

    (T : E →L[ℝ] E) (delta : ℝ)

    (u : E) (hu : u ≠ 0) (heigen : T u = delta • u) :

    ¬ ∃ R : E →L[ℝ] E, ∀ x : E, R (T x - delta • x) = x := by

  rintro ⟨R, hR⟩

  have h := hR u

  rw [heigen, sub_self, map_zero] at h

  exact hu h.symm



/-- A concrete positive shift for which the shifted map is zero. -/

theorem positivity_alone_does_not_supply_the_shifted_bound :

    ∃ (T : ℝ →L[ℝ] ℝ) (delta : ℝ), 0 < delta ∧

      ¬ ∃ kappa : ℝ, 0 < kappa ∧

        ∀ u : ℝ, kappa * ‖u‖ ≤ ‖T u - delta • u‖ := by

  refine ⟨ContinuousLinearMap.id ℝ ℝ, 1, by norm_num, ?_⟩

  rintro ⟨kappa, hkappa, hbound⟩

  exact resonance_excludes_positive_shifted_lower_bound

    (ContinuousLinearMap.id ℝ ℝ) 1 kappa hkappa 1 (by norm_num) (by simp) (hbound 1)

end SpectralBoundary



run_cmd recordBoundary "END_PARENT_SPECTRAL_BOUNDARY_CHECK_END"



/-! A scalar Hilbert-scale boundary check.  This does not instantiate Raw,

nor assert a counterexample to the original geometric theorem. -/

namespace HigherScaleBoundary



def exponent (n : ℕ) : ℝ := (4 / 3 : ℝ) ^ n

def weight (s : ℝ) (n : ℕ) : ℝ := Real.exp (s * exponent n)

def kernelVector (n : ℕ) : ℝ := Real.exp (4 - 4 * exponent n)

def Domain (s : ℝ) (u : ℕ → ℝ) : Prop :=

  Summable (fun n => (weight s n * u n) ^ 2)



def principal (u : ℕ → ℝ) (n : ℕ) : ℝ := weight 1 n * u n

def perturbation (u : ℕ → ℝ) : ℕ → ℝ

  | 0 => -(Real.exp 1 * u 0)

  | n + 1 => -u n



theorem weighted_kernel (s : ℝ) (n : ℕ) :

    weight s n * kernelVector n = Real.exp (4 + (s - 4) * exponent n) := by

  dsimp only [weight, kernelVector]

  rw [← Real.exp_add]

  congr 1

  ring



theorem consecutive_scale_weights (n : ℕ) : weight 3 (n + 1) = weight 4 n := by

  dsimp only [weight, exponent]

  rw [pow_succ]

  congr 1

  ring



theorem kernel_recurrence (n : ℕ) :

    weight 1 (n + 1) * kernelVector (n + 1) = kernelVector n := by

  rw [weighted_kernel]

  dsimp only [kernelVector, exponent]

  rw [pow_succ]

  congr 1

  ring



theorem kernel_in_low_domain : Domain 1 kernelVector := by

  have hg : Summable (fun n : ℕ => Real.exp 2 * Real.exp ((n : ℝ) * (-2))) :=

    (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-2 : ℝ) < 0)).mul_left _

  apply hg.of_nonneg_of_le (fun n => sq_nonneg (weight 1 n * kernelVector n))

  intro n

  rw [weighted_kernel, pow_two, ← Real.exp_add, ← Real.exp_add]

  apply Real.exp_le_exp.mpr

  have h : 1 + (n : ℝ) * (1 / 3) ≤ exponent n := by

    simpa only [exponent, show (1 + (1 / 3 : ℝ)) = 4 / 3 by norm_num] using

      (one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) n)

  nlinarith



theorem kernel_not_in_high_domain : ¬ Domain 4 kernelVector := by

  intro h

  have hconst : Summable (fun _ : ℕ => (Real.exp 4) ^ 2) := by

    simpa only [Domain, weighted_kernel, sub_self, zero_mul, add_zero] using h

  have hzero : (Real.exp 4) ^ 2 = 0 := (summable_const_iff ((Real.exp 4) ^ 2)).mp hconst

  exact (ne_of_gt (sq_pos_of_pos (Real.exp_pos 4))) hzero



theorem kernel_in_order_three : Domain 3 kernelVector := by

  have hg : Summable (fun n : ℕ => Real.exp 6 * Real.exp ((n : ℝ) * (-2 / 3))) :=

    (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-2 / 3 : ℝ) < 0)).mul_left _

  apply hg.of_nonneg_of_le (fun n => sq_nonneg (weight 3 n * kernelVector n))

  intro n

  rw [weighted_kernel, pow_two, ← Real.exp_add, ← Real.exp_add]

  apply Real.exp_le_exp.mpr

  have h : 1 + (n : ℝ) * (1 / 3) ≤ exponent n := by

    simpa only [exponent, show (1 + (1 / 3 : ℝ)) = 4 / 3 by norm_num] using

      (one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) n)

  nlinarith



theorem perturbation_does_not_preserve_order_three :

    ¬ Domain 3 (perturbation kernelVector) := by

  intro h

  change Summable (fun n => (weight 3 n * perturbation kernelVector n) ^ 2) at h

  have ht := (summable_nat_add_iff 1).mpr h

  have hconst : Summable (fun _ : ℕ => (Real.exp 4) ^ 2) := by

    simpa only [perturbation, mul_neg, neg_sq, consecutive_scale_weights,

      weighted_kernel, sub_self, zero_mul, add_zero] using ht

  have hzero : (Real.exp 4) ^ 2 = 0 := (summable_const_iff ((Real.exp 4) ^ 2)).mp hconst

  exact (ne_of_gt (sq_pos_of_pos (Real.exp_pos 4))) hzero



theorem kernel_solves_low_equation :

    ∀ n, principal kernelVector n + perturbation kernelVector n = 0 := by

  intro n

  cases n with

  | zero => simp [principal, perturbation, weight, kernelVector, exponent]

  | succ n =>

    change weight 1 (n + 1) * kernelVector (n + 1) + -kernelVector n = 0

    rw [kernel_recurrence, add_neg_cancel]



theorem principal_domain_iff (s : ℝ) (u : ℕ → ℝ) :

    Domain (s - 1) (principal u) ↔ Domain s u := by

  have heq (n : ℕ) : weight (s - 1) n * principal u n = weight s n * u n := by

    dsimp only [weight, principal]

    rw [← mul_assoc, ← Real.exp_add]

    congr 2

    ring

  simp only [Domain, heq]



theorem perturbation_preserves_low_target (u : ℕ → ℝ) (hu : Domain 0 u) :

    Domain 0 (perturbation u) := by

  apply (summable_nat_add_iff 1).mp

  simpa only [Domain, weight, zero_mul, Real.exp_zero, one_mul, perturbation, neg_sq] using hu



theorem perturbation_has_high_compatibility (u : ℕ → ℝ) (hu : Domain 4 u) :

    Domain 3 (perturbation u) := by

  apply (summable_nat_add_iff 1).mp

  simpa only [Domain, perturbation, mul_neg, neg_sq, consecutive_scale_weights] using hu



/-- The failure of lifting is for a scalar scale model only. -/

theorem two_scale_domain_compatibility_does_not_imply_domain_lifting :

    (∀ u, Domain 0 u → Domain 0 (perturbation u)) ∧

    (∀ u, Domain 4 u → Domain 3 (perturbation u)) ∧

    ∃ u : ℕ → ℝ, Domain 1 u ∧ ¬ Domain 4 u ∧

      ∀ n, principal u n + perturbation u n = 0 :=

  ⟨perturbation_preserves_low_target, perturbation_has_high_compatibility,

    kernelVector, kernel_in_low_domain, kernel_not_in_high_domain, kernel_solves_low_equation⟩



end HigherScaleBoundary



run_cmd recordBoundary "ABSTRACT_HIGHER_SCALE_BOUNDARY_END"



#print axioms restrictFiniteJets

#print axioms restrictTargetJets_exact

#print axioms originalSourceInclusion_exact

#print axioms originalSourceInclusion_injective

#print axioms restrictTargetJets_mem_original_target

#print axioms originalTargetInclusion_exact

#print axioms originalTargetInclusion_injective

#print axioms original_asd_source_and_target_inclusions

#print axioms higherPerturbationMap_exact

#print axioms exists_actual_higher_perturbation_map

#print axioms actual_weight_reading_is_bounded

#print axioms actual_end_shifted_bound

#print axioms actual_end_constant_inverse

#print axioms actual_raw_end_constant_inverses

#print axioms actual_raw_end_closed_graphs_and_two_sided_inverses

#print axioms actualCompletedHeight_sublevel_isCompact

#print axioms actual_boundary_is_one_of_the_two_original_boundaries

#print axioms actual_completed_axis_has_smooth_height_freeze

#print axioms original_full_axis_freeze_exists

#print axioms original_bounded_body_has_finite_actual_chart_cover

#print axioms isClosed_positive_attached_end_image

#print axioms original_far_end_in_time_coordinates_isClosed

#print axioms finite_body_and_two_end_square_partition

#print axioms original_full_axis_atlas_has_actual_finite_square_partition

#print axioms actual_chart_comap_measures_are_measure_preserving

#print axioms original_geometry_supplies_freeze_partition_and_actual_chart_measures

#print axioms actual_L2_chart_read_return_and_physical_extension

#print axioms actual_finite_L2_chart_maps_reconstruct_the_same_target

#print axioms original_raw_target_cutoffs_have_exact_physical_reconstruction

#print axioms original_source_and_target_input_cores_are_dense

#print axioms original_first_covariant_jet_cutoff_leibniz

#print axioms original_covariant_action_cutoff_leibniz

#print axioms original_exterior_action_cutoff_commutator

#print axioms original_negative_codifferential_cutoff_commutator

#print axioms original_hodgeAt_add

#print axioms original_hodgeAt_smul

#print axioms original_selfDualPart_cutoff_sum

#print axioms originalCovectorWedge_apply

#print axioms originalCovectorWedge_norm_le

#print axioms originalExteriorCutoffSymbol_apply

#print axioms originalExteriorCutoffSymbol_norm_le

#print axioms original_exterior_representation_cutoff

#print axioms originalCodifferentialCutoffSymbol_toEnd

#print axioms originalCodifferentialCutoffSymbol_norm_le

#print axioms original_codifferential_representation_cutoff

#print axioms original_physical_asd_cutoff_outputs

#print axioms actual_rescaled_radial_unit_norm_sub_le

#print axioms actual_normal_cover_norm_sub_le

#print axioms actual_normal_cover_lipschitz

#print axioms actual_normal_cover_fderiv_norm_le

#print axioms actual_normal_uniformizing_coordinates_lipschitz

#print axioms actual_coordinate_cutoff_pullback_has_bounded_derivative

#print axioms actual_normal_uniformizing_coordinates_norm

#print axioms actual_normal_uniformizing_coordinates_preimage_isCompact

#print axioms actual_coordinate_cutoff_pullback_has_compact_support

#print axioms actual_coordinate_cutoff_pullback_is_memLp_with_bounded_derivative

#print axioms actual_full_cover_split_map_norm

#print axioms actual_full_cover_split_map_surjective

#print axioms actual_full_cover_split_normal_zero_iff

#print axioms full_cover_cutoff_times_supported_test

#print axioms full_cover_deleted_weak_gradient_cutoff

#print axioms actual_coordinate_cutoff_preserves_deleted_weak_gradient

#print axioms actual_coordinate_cutoff_has_deleted_axis_smooth_approximants

#print axioms actual_normal_cover_coframe_smooth

#print axioms actual_normal_cover_coframe_uniform_compact_bounds

#print axioms actual_normal_connection_shear_square_zero

#print axioms actual_surface_metric_coefficients_smooth
#print axioms actual_surface_metric_pairing_smooth
#print axioms actual_cover_metric_pairing_smooth
#print axioms actual_cover_metric_gram_posDef
#print axioms actual_cover_density_smooth
#print axioms actual_raw_cover_density_positive_smooth
#print axioms actual_cover_metric_gram_smooth
#print axioms actual_cover_tangent_eq_normal_chart
#print axioms actual_raw_metric_has_exact_full_cover_value
#print axioms actual_normal_connection_metric_pullback

#print axioms actual_cover_metric_value_positive

#print axioms actual_original_cone_tensor_full_cover_pullback

#print axioms actual_normal_uniformizing_fderiv_tangential

#print axioms actual_normal_uniformizing_fderiv_normal

#print axioms actual_normal_uniformizing_normal_metric_pullback

#print axioms actual_radial_coefficient_eq_parent

#print axioms actual_angular_coefficient_eq_parent

#print axioms actual_normal_plane_complement_dense

#print axioms actual_off_axis_source_eq

#print axioms actual_full_source_subset_closure_off_axis

#print axioms actual_orbifold_tensor_lift_unique

#print axioms originalFullCoverTensorRead

#print axioms originalFullCoverTensorDerivativeRead

#print axioms original_orbifold_core_cover_read_value

#print axioms original_adjoint_matrix_read_injective

#print axioms original_adjoint_matrix_return_read

#print axioms original_adjoint_range_preserves_smooth_first_jet_approximation

#print axioms actual_coordinate_cutoff_has_adjoint_smooth_approximants

#print axioms resonance_excludes_positive_shifted_lower_bound

#print axioms resonance_excludes_shifted_spatial_left_inverse

#print axioms positivity_alone_does_not_supply_the_shifted_bound

#print axioms HigherScaleBoundary.kernel_in_low_domain

#print axioms HigherScaleBoundary.kernel_not_in_high_domain

#print axioms HigherScaleBoundary.kernel_solves_low_equation

#print axioms HigherScaleBoundary.two_scale_domain_compatibility_does_not_imply_domain_lifting

#print axioms HigherScaleBoundary.kernel_in_order_three

#print axioms HigherScaleBoundary.perturbation_does_not_preserve_order_three



#print axioms actual_normal_cover_coframe_det_one
#print axioms actual_cover_metric_gram_coframe_congruence
#print axioms actual_cover_metric_det_eq_surface
#print axioms actual_cover_density_eq_surface

#print axioms actual_normal_plane_cover_measurePreserving
#print axioms actual_normal_uniformizing_coordinates_measurePreserving

#print axioms actual_normal_uniformizing_coordinates_cover_volume_preserving
#print axioms actual_full_cover_volume_lintegral

#print axioms actual_native_cone_tensor_coframe
#print axioms actual_native_cone_coframe_det
#print axioms actual_native_cone_density_eq_cover_div_degree

#print axioms actual_normal_coordinate_axis_volume_zero
#print axioms actual_native_cone_coordinate_volume_normalized
#print axioms actual_full_cover_volume_map_degree

#print axioms actual_native_normal_coordinates_target
#print axioms actual_native_normal_coordinates_symm_smooth

#print axioms actual_raw_native_normal_metric_density

#print axioms actual_native_normal_coordinates_mfderiv_isInvertible
#print axioms actual_native_physical_inclusion_mfderiv_isInvertible

#print axioms actual_native_normal_coordinates_symm_tangent

#print axioms actual_raw_native_physical_chart_density

#print axioms actual_physical_chart_transition_smooth
#print axioms actual_physical_chart_transition_jacobian

#print axioms actual_physical_chart_inverse_transition_derivative
#print axioms actual_physical_chart_metric_gram_transition
#print axioms actual_physical_chart_density_integral

#print axioms actual_original_volume_preferred_inverse_map
#print axioms actual_physical_chart_transition_test_image

#print axioms actual_chart_metric_measure_map
#print axioms actual_original_volume_chart_overlap
#print axioms actual_original_volume_chart_map

#print axioms actual_raw_original_native_chart_volume_map
#print axioms actual_raw_original_uniformizing_volume_map

#print axioms actual_original_uniformizing_domain_eq
#print axioms actual_original_uniformizing_physical_point_eq

#print axioms actual_raw_original_atlas_smooth_cover_volume_map
#print axioms actual_raw_positive_smooth_physical_cover_density

#print axioms actual_raw_original_cover_point_measurePreserving

#print axioms actual_raw_original_cover_point_L2_pullback

#print axioms actual_tensor_eval_le_HS

#print axioms actual_raw_tensor_eval_physical_HS

#print axioms actual_raw_cover_tangent_physical_norm_sq
#print axioms actual_raw_cover_tensor_uniform_compact_bound
#print axioms actual_raw_original_tensor_lift_component_L2
#print axioms actual_raw_original_core_full_axis_component_L2
#print axioms actual_cover_metric_uniform_compact_coercivity
#print axioms actual_raw_cover_frame_inverse_uniform_compact_coercivity
#print axioms actual_raw_cover_frame_inverse_uniform_compact_bound
#print axioms actual_raw_original_tensor_lift_two_sided_compact_bound
#print axioms actual_raw_original_core_full_axis_tensor_L2
#print axioms actual_raw_original_core_physical_covariant_jet_L2
#print axioms actual_raw_scalar_first_jet_native_value
#print axioms actual_raw_scalar_first_cover_jet_equation
#print axioms actual_raw_scalar_cover_derivative_compact_bound
#print axioms actual_raw_original_scalar_core_full_axis_first_derivative_L2


section ActualGeneralTensorCoverGeometry

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

section ActualBundledCoverMetric

set_option synthInstance.maxHeartbeats 100000

def actualFiniteBilinearContinuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun u := LinearMap.toContinuousLinearMap (B u)
    map_add' := by
      intro u v
      ext w
      change B (u + v) w = B u w + B v w
      simp only [map_add,LinearMap.add_apply]
    map_smul' := by
      intro r u
      ext w
      change B (r • u) w = r * B u w
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] }

/-- Bundling the already proved actual full-cover pullback metric, for using
its genuine Levi-Civita formula. Its values remain the original cover values. -/
def actualCoverSmoothMetric (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) :
    SmoothMetric (n := 4) (Model 4) := by
  let B : (z : Model 4) → TangentSpace (𝓡 4) z →ₗ[ℝ] TangentSpace (𝓡 4) z →ₗ[ℝ] ℝ := fun z =>
    (actualCoverMetricBilinForm n b a z).compl₁₂
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toLinearEquiv.toLinearMap
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toLinearEquiv.toLinearMap
  let t : (z : Model 4) → TangentSpace (𝓡 4) z →L[ℝ] TangentSpace (𝓡 4) z →L[ℝ] ℝ := fun z =>
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (B z)).toContinuousLinearMap
  refine {tensor := t, symmetric := ?_, positive := ?_, coefficients_smooth := ?_}
  · intro z u v
    change actualCoverMetricValue n b a z _ _ = actualCoverMetricValue n b a z _ _
    exact actual_cover_metric_value_symmetric n b a z _ _
  · intro z v hv
    change 0 < actualCoverMetricValue n b a z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) v)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) v)
    apply actual_cover_metric_value_positive
    intro h0
    apply hv
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).injective
    simpa only [map_zero] using h0
  · intro p i j
    change ContDiffOn ℝ ∞ (fun z => actualCoverMetricValue n b a ((extChartAt (𝓡 4) p).symm z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ((extChartAt (𝓡 4) p).symm z)) (chartFrame p z i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ((extChartAt (𝓡 4) p).symm z)) (chartFrame p z j)))
        (extChartAt (𝓡 4) p).target
    simpa [chartFrame,extChartAt_model_space_eq_id] using
      (actual_cover_metric_pairing_smooth n b a ha (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j)).contDiffOn

theorem actual_cover_smooth_metric_tensor_value (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (z : Model 4) (u v : TangentSpace (𝓡 4) z) :
    (actualCoverSmoothMetric n b a ha).tensor z u v = actualCoverMetricValue n b a z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) v) := rfl

theorem actual_cover_smooth_metric_christoffel_smooth (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) (out i j : Fin 4) :
    ContDiff ℝ ∞ (fun z => CovariantSobolev.christoffel (actualCoverSmoothMetric n b a ha)
      (0 : Model 4) z out i j) := by
  apply contDiffOn_univ.mp
  simpa [extChartAt_model_space_eq_id] using
    ChartLeviCivita.christoffel_smooth (actualCoverSmoothMetric n b a ha) (0 : Model 4) out i j

theorem actual_raw_original_metric_is_same_bundled_cover_pullback
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (u v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    S.metricData.metric.tensor (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
      (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z u)
      (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z v) =
      (actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
        (hGeom.metric.2.1.2.1 s)).tensor z.val
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  rw [actual_raw_metric_has_exact_full_cover_value S hGeom s z,
    actual_cover_smooth_metric_tensor_value,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

end ActualBundledCoverMetric

run_cmd recordBoundary "ACTUAL_BUNDLED_ORIGINAL_COVER_METRIC_END"


section ActualNormalCoverLocalInverse

theorem actual_normal_uniformizing_fderiv_bijective (n : ℕ) (hn : n ≠ 0)
    {z : Model 4} (hz : ASDGeometry.normalProjection z ≠ 0) :
    Function.Bijective (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z) := by
  have hinj : Function.Injective (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z v = 0 at hv
    apply (actual_full_vector_zero_iff v).mpr
    constructor
    · rw [← actual_normal_uniformizing_fderiv_tangential n hz v,hv,map_zero]
    · apply KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_fderiv_injective hn hz
      rw [← actual_normal_uniformizing_fderiv_normal n hz v,hv,map_zero,map_zero]
  exact ⟨hinj,(LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z).toLinearMap)).mp hinj⟩

def actualNormalUniformizingDerivativeEquiv (n : ℕ) (hn : n ≠ 0)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) : Model 4 ≃L[ℝ] Model 4 :=
  (LinearEquiv.ofBijective (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z).toLinearMap
    (actual_normal_uniformizing_fderiv_bijective n hn hz)).toContinuousLinearEquiv

/-- A genuine local inverse of the ORIGINAL radius-preserving normal cover,
through each specified off-axis covering point. -/
theorem actual_normal_uniformizing_exists_smooth_local_inverse (n : ℕ) (hn : n ≠ 0)
    {z : Model 4} (hz : ASDGeometry.normalProjection z ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Model 4) (Model 4),
      z ∈ e.source ∧ (e : Model 4 → Model 4) = ASDGeometry.normalUniformizingCoordinates n ∧
        ContDiffAt ℝ ∞ e.symm (ASDGeometry.normalUniformizingCoordinates n z) ∧
        e.symm (ASDGeometry.normalUniformizingCoordinates n z) = z := by
  have hf := ASDGeometry.normalUniformizingCoordinates_contDiffAt n hz
  have hd : HasFDerivAt (ASDGeometry.normalUniformizingCoordinates n)
      (actualNormalUniformizingDerivativeEquiv n hn z hz : Model 4 →L[ℝ] Model 4) z :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph (ASDGeometry.normalUniformizingCoordinates n) hd (by simp)
  have hs : z ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  refine ⟨e,hs,rfl,?_,e.left_inv hs⟩
  change ContDiffAt ℝ ∞ (hf.localInverse hd (by simp)) (ASDGeometry.normalUniformizingCoordinates n z)
  exact hf.to_localInverse hd (by simp)

end ActualNormalCoverLocalInverse

run_cmd recordBoundary "ACTUAL_ORIGINAL_NORMAL_COVER_LOCAL_INVERSE_END"



def actualRawAdjointSectionSmoothOn
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (sigma : ASDAdjoint.Section S.bundle)
    (U : Set (ASDGeometry.Complement S.completion)) : Prop := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  exact ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
    (fun q => (⟨q,sigma q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) U

/-- Same globally smooth germ of a genuinely locally smooth actual adjoint
section, with all bundle and native manifold data unchanged. -/
theorem actual_raw_local_adjoint_section_has_global_smooth_germ
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (sigma : ASDAdjoint.Section S.bundle)
    (U : Set (ASDGeometry.Complement S.completion)) (hU : IsOpen U)
    (hsigma : actualRawAdjointSectionSmoothOn S sigma U)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ U) :
    ∃ tau : ASDAdjoint.Section S.bundle,
      ASDAdjoint.SmoothSection S.bundle S.adjoint tau ∧ ∀ᶠ x in 𝓝 q, sigma x = tau x := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨chi,-,hchiU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hU.mem_nhds hq)
  let tau : ASDAdjoint.Section S.bundle := fun x => chi x • sigma x
  have htau : ASDAdjoint.SmoothSection S.bundle S.adjoint tau := by
    change ∀ x, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun y => (⟨y,tau y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) x
    intro x
    by_cases hx : x ∈ tsupport chi
    · have hs := (hsigma x (hchiU hx)).contMDiffAt (hU.mem_nhds (hchiU hx))
      simpa [tau] using chi.contMDiffAt.smul_section hs
    · have hzero : ∀ᶠ y in 𝓝 x, chi y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have hn : y ∉ Function.support chi := fun h => hy (subset_closure h)
        simpa only [Function.mem_support,not_not] using hn
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := ASDAdjoint.AdjointModel)
        (E := ASDAdjoint.Fiber S.bundle) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp only [tau,hy,zero_smul,Bundle.zeroSection]
  refine ⟨tau,htau,?_⟩
  filter_upwards [chi.eventuallyEq_one] with x hx
  simp only [tau,hx,Pi.one_apply,one_smul]

run_cmd recordBoundary "ACTUAL_LOCAL_ADJOINT_GLOBAL_SMOOTH_GERM_END"

#print axioms actual_raw_original_metric_is_same_bundled_cover_pullback
#print axioms actual_cover_smooth_metric_christoffel_smooth
#print axioms actual_normal_uniformizing_exists_smooth_local_inverse
#print axioms actual_raw_local_adjoint_section_has_global_smooth_germ


/-- Agreement of actual native section germs transports through the ORIGINAL
coverPoint to agreement of the ambient localLift germs off the actual axis. -/
theorem actual_raw_local_lift_germ_of_section_germ
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (sigma tau : ASDAdjoint.Section S.bundle)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hgerm : ∀ᶠ q in 𝓝 (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z), sigma q = tau q) :
    ASDAdjoint.localLift S.bundle (S.atlas.charts s) sigma =ᶠ[𝓝 z.val]
      ASDAdjoint.localLift S.bundle (S.atlas.charts s) tau := by
  let C := S.atlas.charts s
  let U := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
  have hpull := (actual_original_cover_point_continuous S.completion nu C.chart).continuousAt.tendsto hgerm
  have hsub : ∀ᶠ w : U in 𝓝 z,
      ASDAdjoint.localLift S.bundle C sigma w.val = ASDAdjoint.localLift S.bundle C tau w.val := by
    filter_upwards [hpull] with w hw
    dsimp only [ASDAdjoint.localLift]
    split_ifs with h
    · exact congrArg (C.fiberIsometry w) hw
    · rfl
  have hwithin := (eventually_nhds_subtype_iff U z
    (fun w => ASDAdjoint.localLift S.bundle C sigma w = ASDAdjoint.localLift S.bundle C tau w)).mp hsub
  rwa [(actual_original_off_axis_source_open S.completion nu C.chart).nhdsWithin_eq z.property] at hwithin

/-- The ORIGINAL cover connection formula extends to a locally smooth actual
section by a genuine global smooth germ, never by strengthening its contract. -/
theorem actual_raw_cover_connection_local_formula
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (hB : ASDAdjoint.CoverConnectionCondition S.bundle (S.atlas.charts s) S.adjoint
      S.reference.val.val S.nativeAdjoint B)
    (sigma : ASDAdjoint.Section S.bundle)
    (U : Set (ASDGeometry.Complement S.completion)) (hU : IsOpen U)
    (hsigma : actualRawAdjointSectionSmoothOn S sigma U)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hz : ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z ∈ U) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    fderiv ℝ (ASDAdjoint.localLift S.bundle (S.atlas.charts s) sigma) z.val v +
      B z.val v (ASDAdjoint.localLift S.bundle (S.atlas.charts s) sigma z.val) =
      (S.atlas.charts s).fiberIsometry z
        (S.nativeAdjoint.val sigma (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
          (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z v)) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let q := ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z
  obtain ⟨tau,htau,hgerm⟩ := actual_raw_local_adjoint_section_has_global_smooth_germ S sigma U hU hsigma q hz
  have hlift := actual_raw_local_lift_germ_of_section_germ S s sigma tau z hgerm
  have hD : S.nativeAdjoint.val sigma q = S.nativeAdjoint.val tau q :=
    S.nativeAdjoint.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (((hsigma q hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))
      (htau.contMDiffAt.mdifferentiableAt (by simp)) Filter.univ_mem hgerm
  have hnative := hB.2.2 tau htau z v
  rw [fderivWithin_of_isOpen (actual_original_off_axis_source_open S.completion nu (S.atlas.charts s).chart)
    z.property] at hnative
  rw [← hlift.fderiv_eq (𝕜 := ℝ),← hlift.eq_of_nhds,← hD] at hnative
  exact hnative

run_cmd recordBoundary "ACTUAL_ORIGINAL_LOCAL_COVER_CONNECTION_FORMULA_END"


/-- A genuine local physical chart through each actual cover point. Its inverse
is literally the ORIGINAL uniformizing map into the original physical complement. -/
theorem actual_original_cover_local_physical_chart
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (n : ℕ) (hn : n ≠ 0) (C : ASDGeometry.AdaptedNormalChart G)
    (hP : Nonempty (ASDGeometry.Complement G))
    (z0 : ASDAdjoint.OffAxisSource (G := G) n C) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ c : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4),
      z0.val ∈ c.target ∧ c.target ⊆ ASDAdjoint.OffAxisSource (G := G) n C ∧
      (c.symm : Model 4 → ASDGeometry.Complement G) =
        (actualNativeNormalCoordinates G C hP).symm ∘ ASDGeometry.normalUniformizingCoordinates n ∧
      ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source ∧
      c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (ASDGeometry.Complement G) ∧
      ∀ w : ASDAdjoint.OffAxisSource (G := G) n C, w.val ∈ c.target →
        c.symm w.val = ASDAdjoint.coverPoint n C w := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let E := actualNativeNormalCoordinates G C hP
  let F := ASDGeometry.normalUniformizingCoordinates n
  have hOff := (congrArg (fun U : Set (Model 4) => z0.val ∈ U)
    (actual_off_axis_source_eq n C)).mp z0.property
  obtain ⟨eF,heF0,heFfun,_,_⟩ := actual_normal_uniformizing_exists_smooth_local_inverse n hn hOff.2
  let c := E.trans eF.symm
  have htarget : c.target = eF.source ∩ F ⁻¹' E.target := by
    ext w
    change (w ∈ eF.source ∧ eF w ∈ E.target) ↔ (w ∈ eF.source ∧ F w ∈ E.target)
    rw [congrFun heFfun w]
  have hF0 : F z0.val ∈ E.target := by
    change z0.val ∈ F ⁻¹' E.target
    exact (congrArg (fun U : Set (Model 4) => z0.val ∈ U)
      (actual_original_uniformizing_domain_eq G n C hP)).mpr z0.property
  have hc0 : z0.val ∈ c.target := by rw [htarget]; exact ⟨heF0,hF0⟩
  have hcsub : c.target ⊆ ASDAdjoint.OffAxisSource (G := G) n C := by
    intro w hw
    rw [htarget] at hw
    rw [← actual_original_uniformizing_domain_eq G n C hP]
    exact hw.2
  have hcinv : (c.symm : Model 4 → ASDGeometry.Complement G) = E.symm ∘ F := by
    funext w
    change E.symm (eF w) = E.symm (F w)
    exact congrArg E.symm (congrFun heFfun w)
  have hcsmooth : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target := by
    rw [hcinv]
    apply (actual_native_normal_coordinates_symm_smooth G C hP).comp
    · intro w hw
      have hOff := hcsub hw
      rw [actual_off_axis_source_eq] at hOff
      exact (ASDGeometry.normalUniformizingCoordinates_contDiffAt n hOff.2).contMDiffAt.contMDiffWithinAt
    · intro w hw
      exact ((htarget ▸ hw) : w ∈ eF.source ∩ F ⁻¹' E.target).2
  have hforward : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source := by
    intro q hq
    have hqE : q ∈ E.source ∧ E q ∈ eF.target := hq
    have hw := hcsub (c.map_source hq)
    change eF.symm (E q) ∈ ASDAdjoint.OffAxisSource (G := G) n C at hw
    have hnormal := (congrArg (fun U : Set (Model 4) => eF.symm (E q) ∈ U)
      (actual_off_axis_source_eq n C)).mp hw
    have hF : ContDiffAt ℝ ∞ F (eF.symm (E q)) :=
      ASDGeometry.normalUniformizingCoordinates_contDiffAt n hnormal.2
    have hd : HasFDerivAt eF
        (actualNormalUniformizingDerivativeEquiv n hn (eF.symm (E q)) hnormal.2 : Model 4 →L[ℝ] Model 4)
        (eF.symm (E q)) := by
      rw [heFfun]
      exact (hF.differentiableAt (by simp)).hasFDerivAt
    have hInv := eF.contDiffAt_symm hqE.2 hd (by simpa only [heFfun] using hF)
    exact (hInv.contMDiffAt.comp q
      ((actual_native_normal_coordinates_smooth G C hP q hqE.1).contMDiffAt
        (E.open_source.mem_nhds hqE.1))).contMDiffWithinAt
  refine ⟨c,hc0,hcsub,hcinv,hcsmooth,hforward,
    c.mem_maximalAtlas_of_contMDiffOn hforward hcsmooth,?_⟩
  intro w _
  rw [hcinv]
  exact actual_original_uniformizing_physical_point_eq G n C hP w

run_cmd recordBoundary "ACTUAL_ORIGINAL_LOCAL_PHYSICAL_COVER_CHART_END"

#print axioms actual_raw_cover_connection_local_formula
#print axioms actual_original_cover_local_physical_chart

section ActualArbitraryNativeChart

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

/-- Coordinate fields in an actual smooth partial chart of the unchanged
native manifold, defined by its genuine tangent pullback. -/
def actualChartCoordinateField (c : OpenPartialHomeomorph M (Model 4)) (v : Model 4) :
    (q : M) → TangentSpace (𝓡 4) q :=
  _root_.VectorField.mpullback (𝓡 4) 𝓘(ℝ,Model 4) c
    (fun z => (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)

theorem actual_chart_mfderiv_isInvertible
    (c : OpenPartialHomeomorph M (Model 4))
    (hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target)
    {q : M} (hq : q ∈ c.source) :
    (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) c q).IsInvertible := by
  exact isInvertible_mfderiv_extend
    (c.mem_maximalAtlas_of_contMDiffOn (hc.of_le (by simp)) (hi.of_le (by simp))) hq

theorem actual_chart_coordinate_field_smoothAt
    (c : OpenPartialHomeomorph M (Model 4))
    (hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target)
    (v : Model 4) {q : M} (hq : q ∈ c.source) :
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x,actualChartCoordinateField c v x⟩ : TangentBundle (𝓡 4) M)) q := by
  have hv : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4).tangent ∞
      (fun z : Model 4 => (⟨z,(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v⟩ :
        TangentBundle 𝓘(ℝ,Model 4) (Model 4))) (c q) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hv.mpullback_vectorField_preimage
    ((hc q hq).contMDiffAt (c.open_source.mem_nhds hq))
    (actual_chart_mfderiv_isInvertible c hc hi hq) (by simp)

theorem actual_chart_coordinate_field_inverse
    (c : OpenPartialHomeomorph M (Model 4))
    (hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target)
    (v : Model 4) {z : Model 4} (hz : z ∈ c.target) :
    actualChartCoordinateField c v (c.symm z) =
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) c.symm z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) := by
  have hd : c.MDifferentiable (𝓡 4) 𝓘(ℝ,Model 4) :=
    ⟨hc.mdifferentiableOn (by simp),hi.mdifferentiableOn (by simp)⟩
  unfold actualChartCoordinateField
  rw [_root_.VectorField.mpullback_apply]
  apply (actual_chart_mfderiv_isInvertible c hc hi (c.map_target hz)).inverse_apply_eq.mpr
  have he := DFunLike.congr_fun (hd.comp_symm_deriv hz)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  convert he.symm using 1 <;> rfl

theorem actual_chart_coordinate_fields_commute
    (c : OpenPartialHomeomorph M (Model 4))
    (hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
    (v w : Model 4) {q : M} (hq : q ∈ c.source) :
    _root_.VectorField.mlieBracket (𝓡 4)
      (actualChartCoordinateField c v) (actualChartCoordinateField c w) q = 0 := by
  have hv : MDifferentiableAt 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4).tangent
      (fun z : Model 4 => (⟨z,(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v⟩ :
        TangentBundle 𝓘(ℝ,Model 4) (Model 4))) (c q) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : Model 4 => v) (c q))).mdifferentiableAt (by norm_num)
  have hw : MDifferentiableAt 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4).tangent
      (fun z : Model 4 => (⟨z,(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w⟩ :
        TangentBundle 𝓘(ℝ,Model 4) (Model 4))) (c q) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : Model 4 => w) (c q))).mdifferentiableAt (by norm_num)
  have : IsManifold (𝓡 4) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp)
  have he := _root_.VectorField.mpullback_mlieBracket hv hw
    ((hc q hq).contMDiffAt (c.open_source.mem_nhds hq)) (by simp)
  have hz : _root_.VectorField.mlieBracket 𝓘(ℝ,Model 4)
      (fun z => (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
      (fun z => (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w) = 0 := by
    rw [← _root_.VectorField.mlieBracketWithin_univ,
      _root_.VectorField.mlieBracketWithin_eq_lieBracketWithin,
      _root_.VectorField.lieBracketWithin_univ]
    funext z
    change (fderiv ℝ (fun _ : Model 4 => w) z) v - (fderiv ℝ (fun _ : Model 4 => v) z) w = 0
    simp
  rw [hz] at he
  simpa only [actualChartCoordinateField,_root_.VectorField.mpullback_zero,Pi.zero_apply] using he.symm

theorem actual_chart_scalar_coordinate_chain
    (c : OpenPartialHomeomorph M (Model 4))
    (hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target)
    (f : M → ℝ) {z : Model 4} (hz : z ∈ c.target)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f (c.symm z)) (v : Model 4) :
    mvfderiv (𝓡 4) f (c.symm z) (actualChartCoordinateField c v (c.symm z)) =
      fderiv ℝ (f ∘ c.symm) z v := by
  rw [actual_chart_coordinate_field_inverse c hc hi v hz]
  have hinv := ((hi z hz).contMDiffAt (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have he := mvfderiv_comp_apply z hf hinv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  rw [mvfderiv_eq_fderiv] at he
  simp only [ContinuousLinearMap.comp_apply] at he
  change fderiv ℝ (f ∘ c.symm) z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) = _ at he
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  exact he.symm

theorem actual_chart_metric_directional
    (g : SmoothMetric (n := 4) M) (c : OpenPartialHomeomorph M (Model 4))
    (hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target)
    (H : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hH : ∀ z ∈ c.target, ∀ j k : Fin 4, g.tensor (c.symm z)
      (actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ j) (c.symm z))
      (actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ k) (c.symm z)) = H z j k)
    {z : Model 4} (hz : z ∈ c.target) (i j k : Fin 4) :
    mvfderiv (𝓡 4) (fun q => g.tensor q
      (actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ j) q)
      (actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ k) q)) (c.symm z)
      (actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ i) (c.symm z)) =
        fderiv ℝ (fun w => H w j k) z (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  let X : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := M) :=
    fun l => actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ l)
  have hX (l : Fin 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q,X l q⟩ : TangentBundle (𝓡 4) M)) c.source :=
    fun q hq => (actual_chart_coordinate_field_smoothAt c hc hi _ hq).contMDiffWithinAt
  let f : M → ℝ := fun q => g.tensor q (X j q) (X k q)
  have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f (c.symm z) := by
    have hs := LeviCivitaSmooth.metric_pairing_contMDiffOn g c.source c.open_source
      (X j) (X k) (hX j) (hX k)
    exact ((hs _ (c.map_target hz)).contMDiffAt
      (c.open_source.mem_nhds (c.map_target hz))).mdifferentiableAt (by simp)
  have he := actual_chart_scalar_coordinate_chain c hc hi f hz hf
    (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have heq : (f ∘ c.symm) =ᶠ[𝓝 z] (fun w => H w j k) := by
    filter_upwards [c.open_target.mem_nhds hz] with w hw
    exact hH w hw j k
  rw [heq.fderiv_eq] at he
  exact he

/-- Koszul in any genuine smooth physical chart, for the ORIGINAL native
Levi-Civita connection. The chart has not replaced the manifold atlas. -/
theorem actual_chart_native_leviCivita_pairing
    (g : SmoothMetric (n := 4) M) (c : OpenPartialHomeomorph M (Model 4))
    (hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target)
    (H : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hH : ∀ z ∈ c.target, ∀ j k : Fin 4, g.tensor (c.symm z)
      (actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ j) (c.symm z))
      (actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ k) (c.symm z)) = H z j k)
    {z : Model 4} (hz : z ∈ c.target) (i j k : Fin 4) :
    g.tensor (c.symm z)
      (CovariantSobolev.leviCivitaFormula g
        (actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ j))
        (actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ i)) (c.symm z))
      (actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ k) (c.symm z)) =
      (fderiv ℝ (fun w => H w j k) z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
       fderiv ℝ (fun w => H w k i) z (EuclideanSpace.basisFun (Fin 4) ℝ j) -
       fderiv ℝ (fun w => H w i j) z (EuclideanSpace.basisFun (Fin 4) ℝ k)) / 2 := by
  let X : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := M) :=
    fun l => actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ l)
  have hX (l : Fin 4) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q => (⟨q,X l q⟩ : TangentBundle (𝓡 4) M)) (c.symm z) :=
    (actual_chart_coordinate_field_smoothAt c hc hi _ (c.map_target hz)).mdifferentiableAt (by simp)
  have he := LeviCivitaKoszul.koszul g (c.symm z) (X i) (X j) (X k) (hX i) (hX j) (hX k)
  have hb (s t : Fin 4) : _root_.VectorField.mlieBracket (𝓡 4) (X s) (X t) (c.symm z) = 0 :=
    actual_chart_coordinate_fields_commute c hc _ _ (c.map_target hz)
  have hd (s t r : Fin 4) : mvfderiv (𝓡 4) (fun q => g.tensor q (X s q) (X t q))
      (c.symm z) (X r (c.symm z)) =
      fderiv ℝ (fun w => H w s t) z (EuclideanSpace.basisFun (Fin 4) ℝ r) :=
    actual_chart_metric_directional g c hc hi H hH hz r s t
  simpa only [hb,hd,map_zero,zero_apply,sub_zero,add_zero,X] using he

end ActualArbitraryNativeChart

run_cmd recordBoundary "ACTUAL_ARBITRARY_NATIVE_CHART_COORDINATE_FIELDS_END"

/-- The derivative of the literal physical uniformizing map is the ORIGINAL
coverTangent. No replacement tangent readout is selected. -/
theorem actual_original_physical_uniformizing_tangent
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (n : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (hP : Nonempty (ASDGeometry.Complement G))
    (z : ASDAdjoint.OffAxisSource (G := G) n C) (v : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv 𝓘(ℝ,Model 4) (𝓡 4)
      ((actualNativeNormalCoordinates G C hP).symm ∘ ASDGeometry.normalUniformizingCoordinates n)
      z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
        ASDAdjoint.coverTangent n C z v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let E := actualNativeNormalCoordinates G C hP
  let F := ASDGeometry.normalUniformizingCoordinates n
  have hOff := (congrArg (fun U : Set (Model 4) => z.val ∈ U)
    (actual_off_axis_source_eq n C)).mp z.property
  have hNon : ASDGeometry.normalProjection (F z.val) ≠ 0 := fun h =>
    hOff.2 ((actual_normal_uniformizing_projection_zero_iff n z.val).mp h)
  have hN : ¬ (F z.val 2 = 0 ∧ F z.val 3 = 0) := fun h =>
    hNon ((actual_normal_projection_zero_iff (F z.val)).mpr h)
  have hzE : F z.val ∈ E.target :=
    (congrArg (fun U : Set (Model 4) => z.val ∈ U)
      (actual_original_uniformizing_domain_eq G n C hP)).mpr z.property
  have hE := ((actual_native_normal_coordinates_symm_smooth G C hP _ hzE).contMDiffAt
    (E.open_target.mem_nhds hzE)).mdifferentiableAt (by simp)
  have hF := (ASDGeometry.normalUniformizingCoordinates_contDiffAt n hOff.2).contMDiffAt.mdifferentiableAt (by simp)
  rw [mfderiv_comp z.val hE hF]
  simp only [mfderiv_eq_fderiv]
  change mfderiv 𝓘(ℝ,Model 4) (𝓡 4) E.symm (F z.val)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (F z.val)).symm
      (fderiv ℝ F z.val v)) = _
  rw [actual_native_normal_coordinates_symm_tangent G C hP (F z.val) z.property.1 hN]
  exact (actual_cover_tangent_eq_normal_chart n C z hN v).symm

theorem actual_physical_cover_coordinate_field
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (n : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (hP : Nonempty (ASDGeometry.Complement G)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (c : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
      (_hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
      (_hi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target)
      (_hci : (c.symm : Model 4 → ASDGeometry.Complement G) =
        (actualNativeNormalCoordinates G C hP).symm ∘ ASDGeometry.normalUniformizingCoordinates n)
      (z : ASDAdjoint.OffAxisSource (G := G) n C), z.val ∈ c.target → ∀ v : Model 4,
      actualChartCoordinateField c v (c.symm z.val) = ASDAdjoint.coverTangent n C z v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro c hc hi hci z hz v
  rw [actual_chart_coordinate_field_inverse c hc hi v hz,hci]
  exact actual_original_physical_uniformizing_tangent G n C hP z v

theorem actual_cover_smooth_metric_chartMetric_value
    (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (z : Model 4) (i j : Fin 4) :
    CovariantSobolev.chartMetric (actualCoverSmoothMetric n b a ha) (0 : Model 4) z i j =
      actualCoverMetricValue n b a z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
  change (actualCoverSmoothMetric n b a ha).tensor ((extChartAt (𝓡 4) (0 : Model 4)).symm z)
    (chartFrame (0 : Model 4) z i) (chartFrame (0 : Model 4) z j) = _
  rw [actual_cover_smooth_metric_tensor_value]
  simp [chartFrame]

run_cmd recordBoundary "ACTUAL_PHYSICAL_COVER_CHART_TANGENT_BINDING_END"

#print axioms actual_chart_coordinate_field_smoothAt
#print axioms actual_chart_coordinate_field_inverse
#print axioms actual_chart_coordinate_fields_commute
#print axioms actual_chart_native_leviCivita_pairing
#print axioms actual_original_physical_uniformizing_tangent
#print axioms actual_physical_cover_coordinate_field

theorem actual_raw_physical_cover_chart_metric
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (c : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (Model 4))
      (_hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
      (_hi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target)
      (_hci : (c.symm : Model 4 → ASDGeometry.Complement S.completion) =
        (actualNativeNormalCoordinates S.completion (S.atlas.charts s).chart hP).symm ∘
          ASDGeometry.normalUniformizingCoordinates nu)
      (_hct : c.target ⊆ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      ∀ z ∈ c.target, ∀ i j : Fin 4,
      S.metricData.metric.tensor (c.symm z)
        (actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ i) (c.symm z))
        (actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ j) (c.symm z)) =
      CovariantSobolev.chartMetric
        (actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
          (hGeom.metric.2.1.2.1 s)) (0 : Model 4) z i j := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro c hc hi hci hct z hz i j
  let zz : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hct hz⟩
  have hpt : c.symm z = ASDAdjoint.coverPoint nu (S.atlas.charts s).chart zz := by
    rw [hci]
    exact actual_original_uniformizing_physical_point_eq S.completion nu (S.atlas.charts s).chart hP zz
  rw [actual_physical_cover_coordinate_field S.completion nu (S.atlas.charts s).chart hP c hc hi hci zz hz,
    actual_physical_cover_coordinate_field S.completion nu (S.atlas.charts s).chart hP c hc hi hci zz hz,
    hpt,actual_raw_metric_has_exact_full_cover_value S hGeom s zz,
    actual_cover_smooth_metric_chartMetric_value]

section ActualChristoffelContraction

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

/-- Exact contraction of the ORIGINAL Christoffel formula against the same
metric matrix. This is the inverse-Gram step in native LC transport. -/
theorem actual_christoffel_metric_contraction
    (g : SmoothMetric (n := 4) M) (a : M) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) a).target) (i j k : Fin 4) :
    (∑ o : Fin 4, CovariantSobolev.christoffel g a z o i j *
      CovariantSobolev.chartMetric g a z o k) =
      (fderiv ℝ (fun w => CovariantSobolev.chartMetric g a w j k) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i) +
       fderiv ℝ (fun w => CovariantSobolev.chartMetric g a w k i) z
          (EuclideanSpace.basisFun (Fin 4) ℝ j) -
       fderiv ℝ (fun w => CovariantSobolev.chartMetric g a w i j) z
          (EuclideanSpace.basisFun (Fin 4) ℝ k)) / 2 := by
  let H := CovariantSobolev.chartMetric g a
  let f : Fin 4 → ℝ := fun l =>
    fderiv ℝ (fun w => H w l j) z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
    fderiv ℝ (fun w => H w i l) z (EuclideanSpace.basisFun (Fin 4) ℝ j) -
    fderiv ℝ (fun w => H w i j) z (EuclideanSpace.basisFun (Fin 4) ℝ l)
  have hcontract : (∑ o : Fin 4, ((H z)⁻¹.mulVec f) o * H z o k) = f k := by
    calc
      _ = ((H z).mulVec ((H z)⁻¹.mulVec f)) k := by
        simp only [Matrix.mulVec,dotProduct]
        apply Finset.sum_congr rfl
        intro o _
        have hs : H z o k = H z k o := g.symmetric _ _ _
        rw [hs]
        ring
      _ = f k := by
        rw [Matrix.mulVec_mulVec,ChartLeviCivita.chartMetric_mul_inverse g a z hz,Matrix.one_mulVec]
  have he : (∑ o : Fin 4, CovariantSobolev.christoffel g a z o i j * H z o k) =
      (1 / 2 : ℝ) * ∑ o : Fin 4, ((H z)⁻¹.mulVec f) o * H z o k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    change ((1 / 2 : ℝ) * ((H z)⁻¹.mulVec f) o) * H z o k = _
    ring
  change (∑ o : Fin 4, CovariantSobolev.christoffel g a z o i j * H z o k) = _
  rw [he,hcontract]
  have hsym (r s : Fin 4) : (fun w => H w r s) = (fun w => H w s r) := by
    funext w
    exact g.symmetric _ _ _
  dsimp only [f]
  rw [hsym k j,hsym i k]
  ring

end ActualChristoffelContraction

run_cmd recordBoundary "ACTUAL_ORIGINAL_PHYSICAL_METRIC_KOSZUL_BINDING_END"

theorem actual_raw_cover_vector_eq_of_metric_pairings
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ u v : TangentSpace (𝓡 4) (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z),
      (∀ k : Fin 4, S.metricData.metric.tensor (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) u
        (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ k)) =
        S.metricData.metric.tensor (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) v
          (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ k))) →
      u = v := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro u v h
  let q := ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hk (k : Fin 4) : S.metricData.metric.tensor q (u-v)
      (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (b k)) = 0 := by
    rw [map_sub,sub_apply]
    exact sub_eq_zero.mpr (h k)
  have hall (w : Model 4) : S.metricData.metric.tensor q (u-v)
      (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z w) = 0 := by
    rw [← b.sum_repr w]
    simp only [map_sum,map_smul,hk,smul_zero,Finset.sum_const_zero]
  by_contra hne
  obtain ⟨w,hw⟩ := (actual_raw_cover_tangent_bijective S hGeom s z).2 (u-v)
  have hp := S.metricData.metric.positive q (u-v) (sub_ne_zero.mpr hne)
  have he := hall w
  rw [hw] at he
  linarith

/-- The ORIGINAL native Levi-Civita connection, in a literal branch of the
ORIGINAL physical cover, has exactly the smooth full-axis cover Christoffels. -/
theorem actual_raw_native_leviCivita_in_physical_cover
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (c : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (Model 4))
      (_hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
      (_hi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target)
      (_hci : (c.symm : Model 4 → ASDGeometry.Complement S.completion) =
        (actualNativeNormalCoordinates S.completion (S.atlas.charts s).chart hP).symm ∘
          ASDGeometry.normalUniformizingCoordinates nu)
      (_hct : c.target ⊆ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      z.val ∈ c.target → ∀ i j : Fin 4,
      CovariantSobolev.leviCivitaFormula S.metricData.metric
        (actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ j))
        (actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ i))
        (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) =
      ∑ o : Fin 4, CovariantSobolev.christoffel
        (actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
          (hGeom.metric.2.1.2.1 s)) (0 : Model 4) z.val o i j •
        ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ o) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro c hc hi hci hct z hz i j
  let gC := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
    (hGeom.metric.2.1.2.1 s)
  let H := CovariantSobolev.chartMetric gC (0 : Model 4)
  have hH := actual_raw_physical_cover_chart_metric S hGeom s hP c hc hi hci hct
  have hpt : c.symm z.val = ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z := by
    rw [hci]
    exact actual_original_uniformizing_physical_point_eq S.completion nu (S.atlas.charts s).chart hP z
  apply actual_raw_cover_vector_eq_of_metric_pairings S hGeom s z
  intro k
  have he := actual_chart_native_leviCivita_pairing S.metricData.metric c hc hi H hH hz i j k
  rw [actual_physical_cover_coordinate_field S.completion nu (S.atlas.charts s).chart hP c hc hi hci z hz] at he
  rw [hpt] at he
  rw [he]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  simp_rw [actual_raw_metric_has_exact_full_cover_value S hGeom s z,
    ← actual_cover_smooth_metric_chartMetric_value nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)]
  exact (actual_christoffel_metric_contraction gC (0 : Model 4) z.val
    (by simp) i j k).symm

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_LEVI_CIVITA_COVER_TRANSFER_END"

#print axioms actual_raw_physical_cover_chart_metric
#print axioms actual_christoffel_metric_contraction
#print axioms actual_raw_cover_vector_eq_of_metric_pairings
#print axioms actual_raw_native_leviCivita_in_physical_cover

/-- The actual first jet may be evaluated with any genuinely locally smooth
native fields. Its original connection and all original LC slot corrections
remain literal, with no supplied surrogate jet. -/
theorem actual_raw_first_covariant_jet_on_local_fields
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (_hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (U : Set (ASDGeometry.Complement S.completion)) (_hU : IsOpen U)
      (X : Fin (p+1) → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement S.completion))
      (_hX : ∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,X i q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) U)
      (q : ASDGeometry.Complement S.completion), q ∈ U →
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T 1 q
        (fun i => X i q) =
      S.nativeAdjoint.val (fun x => T x (fun j => X j.succ x)) q (X 0 q) -
        ∑ j : Fin p, T q (fun k =>
          Function.update (fun l => X l.succ) j
            (CovariantSobolev.leviCivitaFormula S.metricData.metric (X j.succ) (X 0)) k q) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro p T hT U hU X hX q hq
  have he := AdjointHigherCovariantJets.iteratedCovariantJet_eq_smoothJetTensor_on
    S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint T hT 1 U hU X hX q hq
  have hv := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
    S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint T hT 1 q)
      (fun i => X i q)
  rw [hv] at he
  simpa only [CovariantSobolev.iteratedCovariantJet,CovariantSobolev.covariantStep,
    CovariantSobolev.tensorRank] using he.symm

run_cmd recordBoundary "ACTUAL_ORIGINAL_FIRST_JET_LOCAL_FIELD_EVALUATION_END"

#print axioms actual_raw_first_covariant_jet_on_local_fields

theorem actual_raw_tensor_component_local_lift_germ
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (hP : Nonempty (ASDGeometry.Complement S.completion))
    (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (c : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (Model 4))
      (_hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
      (_hi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target)
      (_hci : (c.symm : Model 4 → ASDGeometry.Complement S.completion) =
        (actualNativeNormalCoordinates S.completion (S.atlas.charts s).chart hP).symm ∘
          ASDGeometry.normalUniformizingCoordinates nu)
      (_hct : c.target ⊆ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (beta : Fin p → Fin 4)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      z.val ∈ c.target →
      ASDAdjoint.localLift S.bundle (S.atlas.charts s)
        (fun q => T q (fun j => actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ (beta j)) q))
          =ᶠ[𝓝 z.val]
      (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT w
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j))) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro c hc hi hci hct beta z hz
  filter_upwards [c.open_target.mem_nhds hz] with w hw
  have hOff := hct hw
  rw [ASDAdjoint.localLift,dite_eq_left hOff,
    original_orbifold_tensor_lift_value S.bundle (S.atlas.charts s) p T hT ⟨w,hOff⟩]
  apply congrArg ((S.atlas.charts s).fiberIsometry ⟨w,hOff⟩)
  apply congrArg (T (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart ⟨w,hOff⟩))
  funext j
  have hv := actual_physical_cover_coordinate_field S.completion nu (S.atlas.charts s).chart
    hP c hc hi hci ⟨w,hOff⟩ hw (EuclideanSpace.basisFun (Fin 4) ℝ (beta j))
  have hpt : c.symm w = ASDAdjoint.coverPoint nu (S.atlas.charts s).chart ⟨w,hOff⟩ := by
    rw [hci]
    exact actual_original_uniformizing_physical_point_eq S.completion nu (S.atlas.charts s).chart hP ⟨w,hOff⟩
  rwa [hpt] at hv

run_cmd recordBoundary "ACTUAL_ORIGINAL_TENSOR_COMPONENT_LOCAL_LIFT_GERM_END"

#print axioms actual_raw_tensor_component_local_lift_germ

theorem actual_cover_christoffel_uniform_compact_bound
    (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (L : Set (Model 4)) (hL : IsCompact L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ L, ∀ o i j : Fin 4,
      |CovariantSobolev.christoffel (actualCoverSmoothMetric n b a ha) (0 : Model 4) z o i j| ≤ C := by
  let f : Model 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun z o i j =>
    CovariantSobolev.christoffel (actualCoverSmoothMetric n b a ha) (0 : Model 4) z o i j
  have hf : Continuous f := continuous_pi fun o => continuous_pi fun i => continuous_pi fun j =>
    (actual_cover_smooth_metric_christoffel_smooth n b a ha o i j).continuous
  obtain ⟨A,hA⟩ := hL.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 1 A,le_max_left _ _,?_⟩
  intro z hz o i j
  exact (norm_le_pi_norm (f z o i) j).trans
    ((norm_le_pi_norm (f z o) i).trans
      ((norm_le_pi_norm (f z) o).trans ((hA z hz).trans (le_max_right _ _))))

run_cmd recordBoundary "ACTUAL_FULL_AXIS_COVER_CHRISTOFFEL_COMPACT_BOUND_END"

#print axioms actual_cover_christoffel_uniform_compact_bound

/-- The same actual adjoint connection differentiates every original tensor
component in a genuine physical covering chart. The scalar coefficient on the
left is the literal original full-axis tensor lift. -/
theorem actual_raw_tensor_component_cover_connection_formula
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
      ASDAdjoint.CoverConnectionCondition S.bundle (S.atlas.charts s) S.adjoint
        S.reference.val.val S.nativeAdjoint B ∧
      ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
        (_hTs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
        (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
        (c : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (Model 4))
        (_hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
        (_hi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target)
        (_hci : (c.symm : Model 4 → ASDGeometry.Complement S.completion) =
          (actualNativeNormalCoordinates S.completion (S.atlas.charts s).chart hP).symm ∘
            ASDGeometry.normalUniformizingCoordinates nu)
        (_hct : c.target ⊆ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
        z.val ∈ c.target → ∀ (beta : Fin p → Fin 4) (i : Fin 4),
        fderiv ℝ (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT w
          (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j))) z.val
            (EuclideanSpace.basisFun (Fin 4) ℝ i) +
          B z.val (EuclideanSpace.basisFun (Fin 4) ℝ i)
            (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z.val
              (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j))) =
          (S.atlas.charts s).fiberIsometry z
            (S.nativeAdjoint.val
              (fun q => T q (fun j => actualChartCoordinateField c
                (EuclideanSpace.basisFun (Fin 4) ℝ (beta j)) q))
              (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
              (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z
                (EuclideanSpace.basisFun (Fin 4) ℝ i))) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,hB⟩ := hGeom.coverConnection s
  refine ⟨B,hB,?_⟩
  intro p T hTs hT c hc hi hci hct z hz beta i
  let sigma : ASDAdjoint.Section S.bundle := fun q =>
    T q (fun j => actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ (beta j)) q)
  have hsigma : actualRawAdjointSectionSmoothOn S sigma c.source :=
    AdjointTensorEvaluation.tensorEvaluation_contMDiffOn S.bundle S.adjoint T hTs c.source c.open_source
      (fun j => actualChartCoordinateField c (EuclideanSpace.basisFun (Fin 4) ℝ (beta j)))
      (fun j q hq => (actual_chart_coordinate_field_smoothAt c hc hi _ hq).contMDiffWithinAt)
  have hpt : c.symm z.val = ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z := by
    rw [hci]
    exact actual_original_uniformizing_physical_point_eq S.completion nu (S.atlas.charts s).chart hP z
  have hq : ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z ∈ c.source := by
    rw [← hpt]
    exact c.map_target hz
  have he := actual_raw_cover_connection_local_formula S s B hB sigma c.source c.open_source hsigma z hq
    (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hgerm := actual_raw_tensor_component_local_lift_germ S s hP p T hT c hc hi hci hct beta z hz
  rw [hgerm.fderiv_eq (𝕜 := ℝ),hgerm.eq_of_nhds] at he
  exact he

run_cmd recordBoundary "ACTUAL_ORIGINAL_TENSOR_COMPONENT_COVER_CONNECTION_END"

#print axioms actual_raw_tensor_component_cover_connection_formula

/-- Exact ordinary first derivative of every original smooth lifted tensor:
the original native first jet, the SAME adjoint connection, and precisely one
original Levi-Civita correction per old slot. No chart branch is an input. -/
theorem actual_raw_general_tensor_first_cover_jet_equation
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
      ASDAdjoint.CoverConnectionCondition S.bundle (S.atlas.charts s) S.adjoint
        S.reference.val.val S.nativeAdjoint B ∧
      ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
        (_hTs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
        (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
        (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (beta : Fin p → Fin 4) (i : Fin 4),
        fderiv ℝ (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT w
          (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j))) z.val
            (EuclideanSpace.basisFun (Fin 4) ℝ i) +
          B z.val (EuclideanSpace.basisFun (Fin 4) ℝ i)
            (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z.val
              (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j))) -
          (∑ j : Fin p, ∑ o : Fin 4, CovariantSobolev.christoffel
            (actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
              (hGeom.metric.2.1.2.1 s)) (0 : Model 4) z.val o i (beta j) •
            originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z.val
              (Function.update (fun k => EuclideanSpace.basisFun (Fin 4) ℝ (beta k)) j
                (EuclideanSpace.basisFun (Fin 4) ℝ o))) =
          (S.atlas.charts s).fiberIsometry z
            (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T 1
              (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
              (Fin.cons
                (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ i))
                (fun j => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z
                  (EuclideanSpace.basisFun (Fin 4) ℝ (beta j))))) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,hB,hrow⟩ := actual_raw_tensor_component_cover_connection_formula S hGeom s hP
  refine ⟨B,hB,?_⟩
  intro p T hTs hT z beta i
  obtain ⟨c,hz,hct,hci,hi,hc,_,_⟩ := actual_original_cover_local_physical_chart S.completion nu
    (Nat.ne_of_gt hGeom.metric.1) (S.atlas.charts s).chart hP z
  let q := ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let v : Fin p → Model 4 := fun j => e (beta j)
  let Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement S.completion) :=
    fun j => actualChartCoordinateField c (e (beta j))
  let X : Fin (p+1) → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement S.completion) :=
    Fin.cons (actualChartCoordinateField c (e i)) Y
  let Gamma : Fin 4 → Fin 4 → ℝ := fun o r => CovariantSobolev.christoffel
    (actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
      (hGeom.metric.2.1.2.1 s)) (0 : Model 4) z.val o i r
  let N := (S.atlas.charts s).fiberIsometry z
  have hpt : c.symm z.val = q := by
    rw [hci]
    exact actual_original_uniformizing_physical_point_eq S.completion nu (S.atlas.charts s).chart hP z
  have hq : q ∈ c.source := by rw [← hpt]; exact c.map_target hz
  have hframe (r : Fin 4) : actualChartCoordinateField c (e r) q =
      ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (e r) := by
    have he := actual_physical_cover_coordinate_field S.completion nu (S.atlas.charts s).chart
      hP c hc hi hci z hz (e r)
    rwa [hpt] at he
  have hX : ∀ l, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x,X l x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) c.source := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact fun x hx => (actual_chart_coordinate_field_smoothAt c hc hi _ hx).contMDiffWithinAt
    · exact fun x hx => (actual_chart_coordinate_field_smoothAt c hc hi _ hx).contMDiffWithinAt
  have hXval : (fun l => X l q) = Fin.cons
      (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (e i))
      (fun j => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (v j)) := by
    funext l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact hframe i
    · exact hframe (beta j)
  have hLC (j : Fin p) : CovariantSobolev.leviCivitaFormula S.metricData.metric (Y j) (X 0) q =
      ∑ o : Fin 4, Gamma o (beta j) • ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (e o) :=
    actual_raw_native_leviCivita_in_physical_cover S hGeom s hP c hc hi hci hct z hz i (beta j)
  have hcorr (j : Fin p) :
      N (T q (fun k => Function.update Y j
        (CovariantSobolev.leviCivitaFormula S.metricData.metric (Y j) (X 0)) k q)) =
      ∑ o : Fin 4, Gamma o (beta j) •
        originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z.val
          (Function.update v j (e o)) := by
    have hu : (fun k => Function.update Y j
        (CovariantSobolev.leviCivitaFormula S.metricData.metric (Y j) (X 0)) k q) =
        Function.update (fun k => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (v k)) j
          (∑ o : Fin 4, Gamma o (beta j) • ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (e o)) := by
      funext k
      by_cases hkj : k = j
      · subst k
        simpa only [Function.update_self] using hLC j
      · simpa [hkj] using hframe (beta k)
    rw [hu]
    change N ((T q).toMultilinearMap (Function.update
      (fun k => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (v k)) j
        (∑ o : Fin 4, Gamma o (beta j) • ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (e o)))) = _
    rw [MultilinearMap.map_update_sum,map_sum]
    apply Finset.sum_congr rfl
    intro o _
    rw [MultilinearMap.map_update_smul,map_smul]
    congr 1
    have hv : Function.update (fun k => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (v k)) j
        (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (e o)) =
        (fun k => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z ((Function.update v j (e o)) k)) := by
      funext k
      by_cases hkj : k = j <;> simp [hkj]
    rw [hv]
    exact (original_orbifold_tensor_lift_value S.bundle (S.atlas.charts s) p T hT z
      (Function.update v j (e o))).symm
  have he := congrArg N (actual_raw_first_covariant_jet_on_local_fields S p T hTs c.source c.open_source X hX q hq)
  simp only [map_sub,map_sum] at he
  change N (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T 1 q
      (fun l => X l q)) =
    N (S.nativeAdjoint.val (fun x => T x (fun j => Y j x)) q (X 0 q)) -
      ∑ j : Fin p, N (T q (fun k => Function.update Y j
        (CovariantSobolev.leviCivitaFormula S.metricData.metric (Y j) (X 0)) k q)) at he
  erw [hXval] at he
  have hdir : X 0 q = ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (e i) := hframe i
  erw [hdir] at he
  simp_rw [hcorr] at he
  rw [hrow p T hTs hT c hc hi hci hct z hz beta i]
  exact he.symm

run_cmd recordBoundary "ACTUAL_ORIGINAL_GENERAL_TENSOR_FIRST_COVER_JET_END"

#print axioms actual_raw_general_tensor_first_cover_jet_equation

theorem actual_raw_general_tensor_cover_derivative_compact_bound
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (p : ℕ) (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hTs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart), z.val ∈ L →
      ∀ (beta : Fin p → Fin 4) (i : Fin 4),
      ‖fderiv ℝ (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT w
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j))) z.val
          (EuclideanSpace.basisFun (Fin 4) ℝ i)‖ ≤ M *
        (‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
          ASDAdjoint.AdjointModel S.metricData.metric (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
            ASDDomains.coefficientBasis
              (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
                S.reference.val.val S.nativeAdjoint T hTs 1 (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z))‖ +
          ‖originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z.val‖) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,hB,hrow⟩ := actual_raw_general_tensor_first_cover_jet_equation S hGeom s hP
  obtain ⟨A,hA⟩ := hL.exists_bound_of_continuousOn (hB.1.continuousOn.mono hLU)
  obtain ⟨D,hD,hframe⟩ := actual_raw_cover_tensor_uniform_compact_bound S hGeom s L hL
  obtain ⟨C,hC,hGamma⟩ := actual_cover_christoffel_uniform_compact_bound nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s) L hL
  let M := max (D^(p+1)) (max 1 A + (p : ℝ)*4*C)
  have hM : 1 ≤ M := (one_le_pow₀ hD).trans (le_max_left _ _)
  refine ⟨M,hM,?_⟩
  intro T hTs hT z hz beta i
  let q := ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let v : Fin p → Model 4 := fun j => e (beta j)
  let f := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT
  let J := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint T hTs 1
  let H := ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (J q)‖
  let N := (S.atlas.charts s).fiberIsometry z
    (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T 1 q
      (Fin.cons (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (e i))
        (fun j => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (v j))))
  let Gamma : Fin 4 → Fin 4 → ℝ := fun o r => CovariantSobolev.christoffel
    (actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
      (hGeom.metric.2.1.2.1 s)) (0 : Model 4) z.val o i r
  let R := ∑ j : Fin p, ∑ o : Fin 4, Gamma o (beta j) • f z.val (Function.update v j (e o))
  have hfcoord (w : Fin p → Model 4) (hw : ∀ j, ‖w j‖ ≤ 1) : ‖f z.val w‖ ≤ ‖f z.val‖ := by
    simpa only [Finset.prod_const_one,mul_one] using (f z.val).le_opNorm_mul_prod_of_le hw
  have hv : ∀ j, ‖v j‖ ≤ 1 := fun j => by simp only [v,OrthonormalBasis.norm_eq_one,le_refl]
  have hN : ‖N‖ ≤ D^(p+1)*H := by
    rw [LinearIsometryEquiv.norm_map]
    rw [← congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint T hTs 1 q)]
    change ‖J q (Fin.cons (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (e i))
      (fun j => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (v j)))‖ ≤ D^(p+1)*H
    convert hframe z hz ASDDomains.coefficientDimension (p+1) ASDDomains.coefficientBasis
      (J q) (Fin.cons i beta) using 1
    congr 1
    apply congrArg (J q)
    funext l
    exact Fin.cases rfl (fun _ => rfl) l
  have hBf : ‖B z.val (e i) (f z.val v)‖ ≤ max 1 A * ‖f z.val‖ := by
    calc
      _ ≤ ‖B z.val (e i)‖ * ‖f z.val v‖ := (B z.val (e i)).le_opNorm _
      _ ≤ (‖B z.val‖ * ‖e i‖) * ‖f z.val v‖ :=
        mul_le_mul_of_nonneg_right ((B z.val).le_opNorm _) (norm_nonneg _)
      _ = ‖B z.val‖ * ‖f z.val v‖ := by simp only [OrthonormalBasis.norm_eq_one,mul_one]
      _ ≤ max 1 A * ‖f z.val‖ := mul_le_mul
        ((hA z.val hz).trans (le_max_right _ _)) (hfcoord v hv) (norm_nonneg _) (by positivity)
  have hterm (j : Fin p) (o : Fin 4) :
      ‖Gamma o (beta j) • f z.val (Function.update v j (e o))‖ ≤ C * ‖f z.val‖ := by
    rw [norm_smul]
    apply mul_le_mul (hGamma z.val hz o i (beta j))
      (hfcoord _ (fun k => ?_)) (norm_nonneg _) (le_trans zero_le_one hC)
    by_cases hkj : k = j <;> simp [hkj,v,OrthonormalBasis.norm_eq_one]
  have hR : ‖R‖ ≤ (p : ℝ)*4*C*‖f z.val‖ := by
    calc
      _ ≤ ∑ j : Fin p, ‖∑ o : Fin 4, Gamma o (beta j) • f z.val (Function.update v j (e o))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j : Fin p, ∑ o : Fin 4, ‖Gamma o (beta j) • f z.val (Function.update v j (e o))‖ :=
        Finset.sum_le_sum fun j _ => norm_sum_le _ _
      _ ≤ ∑ _j : Fin p, ∑ _o : Fin 4, C * ‖f z.val‖ := by
        apply Finset.sum_le_sum
        intro j _
        exact Finset.sum_le_sum fun o _ => hterm j o
      _ = (p : ℝ)*4*C*‖f z.val‖ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  have he := hrow p T hTs hT z beta i
  change fderiv ℝ (fun w => f w v) z.val (e i) + B z.val (e i) (f z.val v) - R = N at he
  have hd : fderiv ℝ (fun w => f w v) z.val (e i) = N + R - B z.val (e i) (f z.val v) :=
    eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add.mp he)
  calc
    _ = ‖N + R - B z.val (e i) (f z.val v)‖ := congrArg norm hd
    _ ≤ ‖N + R‖ + ‖B z.val (e i) (f z.val v)‖ := norm_sub_le _ _
    _ ≤ (‖N‖ + ‖R‖) + ‖B z.val (e i) (f z.val v)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (D^(p+1)*H + (p : ℝ)*4*C*‖f z.val‖) + max 1 A*‖f z.val‖ :=
      add_le_add (add_le_add hN hR) hBf
    _ = D^(p+1)*H + (max 1 A + (p : ℝ)*4*C)*‖f z.val‖ := by ring
    _ ≤ M*H + M*‖f z.val‖ := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (f z.val).opNorm_nonneg)
    _ = M*(H + ‖f z.val‖) := by ring

run_cmd recordBoundary "ACTUAL_ORIGINAL_GENERAL_TENSOR_COVER_H1_COMPACT_BOUND_END"

#print axioms actual_raw_general_tensor_cover_derivative_compact_bound

def actualFixedTensorEvaluation (p : ℕ) (v : Fin p → Model 4) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) →L[ℝ]
      ASDAdjoint.AdjointModel :=
  ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel v

/-- The ORIGINAL core itself supplies all ordinary coordinate first derivative
L2 data across the actual axis, at every tensor rank and order at least one. -/
theorem actual_raw_original_general_core_full_axis_first_derivative_L2
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion))
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p k : ℕ) (hk : 1 ≤ k)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (beta : Fin p → Fin 4) (i : Fin 4) :
    MemLp (fun z : Model 4 => fderiv ℝ
      (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s) w
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j)))
        z (EuclideanSpace.basisFun (Fin 4) ℝ i)) (2 : ℝ≥0∞)
      (((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal
        (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z))).restrict L) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let C := S.atlas.charts s
  let U := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
  let V := ASDGeometry.uniformizingSource S.completion nu C.chart
  let v := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j)
  let F := originalOrbifoldTensorLift S.bundle C p a.val.val (a.property s)
  let f := fun w => F w v
  let rho := fun z => ENNReal.ofReal (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) z)
  let muc := (volume : Measure (Model 4)).withDensity rho
  let mu := Measure.comap (Subtype.val : U → Model 4) muc
  let j : Fin (k+1) := ⟨1,Nat.lt_succ_of_le hk⟩
  have hjet := actual_raw_original_core_physical_covariant_jet_L2 S p k a j
  have hpull := (actual_raw_original_cover_point_L2_pullback S hGeom hP s _ (hjet.restrict _)).1
  have hzero := actual_raw_original_core_physical_tensor_L2 S p k a
  have hpull0 := (actual_raw_original_cover_point_L2_pullback S hGeom hP s
    (fun q => ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (a.val.val q)‖)
      (hzero.restrict _)).1
  have hFcont : Continuous (fun z : U => F z.val) :=
    (original_orbifold_tensor_lift_smooth S.bundle C p a.val.val (a.property s)).continuousOn.comp_continuous
      continuous_subtype_val (fun z => z.property.1)
  have hFnorm : Continuous (fun z : U => ‖F z.val‖) := by
    let _ : PseudoMetricSpace (ContinuousMultilinearMap ℝ
      (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) := ContinuousMultilinearMap.instPseudoMetricSpace
    have hn : Continuous (fun T : ContinuousMultilinearMap ℝ
        (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel => ‖T‖) :=
      @continuous_norm _ ContinuousMultilinearMap.seminormedAddCommGroup.toSeminormedAddGroup
    exact hn.comp hFcont
  obtain ⟨D,E,hD,hE,hvalueBound⟩ := actual_raw_original_tensor_lift_two_sided_compact_bound S hGeom s L hL
  have hvalue : MemLp (fun z : U => ‖F z.val‖) (2 : ℝ≥0∞) (mu.restrict {z | z.val ∈ L}) := by
    apply ((hpull0.restrict _).const_mul (D^p)).mono' hFnorm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (hL.isClosed.measurableSet.preimage measurable_subtype_coe)] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (F z.val).opNorm_nonneg]
    exact (hvalueBound p a.val.val (a.property s) ASDDomains.coefficientDimension ASDDomains.coefficientBasis z hz).1
  have hf : ContDiffOn ℝ ∞ f V := by
    have he := (actualFixedTensorEvaluation p v).contDiff.comp_contDiffOn
      (original_orbifold_tensor_lift_smooth S.bundle C p a.val.val (a.property s))
    simpa only [actualFixedTensorEvaluation,ContinuousMultilinearMap.apply_apply,Function.comp_def,f,F,V] using he
  have hdf : ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) V :=
    (hf.fderiv_of_isOpen (ASDGeometry.uniformizingSource_isOpen S.completion nu C.chart) (by simp)).clm_apply contDiffOn_const
  have hdcont : Continuous (fun z : U => fderiv ℝ f z.val (EuclideanSpace.basisFun (Fin 4) ℝ i)) :=
    hdf.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property.1)
  obtain ⟨M,hM,hbound⟩ := actual_raw_general_tensor_cover_derivative_compact_bound S hGeom s hP p L hL hLU
  have hoff : MemLp (fun z : U => fderiv ℝ f z.val (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (2 : ℝ≥0∞) (mu.restrict {z | z.val ∈ L}) := by
    apply (((hpull.restrict _).add hvalue).const_mul M).mono' hdcont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (hL.isClosed.measurableSet.preimage measurable_subtype_coe)] with z hz
    exact hbound a.val.val a.val.property.1 (a.property s) z hz beta i
  have hfull := actual_full_cover_local_L2_of_off_axis S.completion nu C.chart rho L hL.isClosed.measurableSet
    (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) hoff
  have hLU' : L ⊆ ASDGeometry.uniformizingSource S.completion nu C.chart := hLU
  rw [Set.inter_eq_left.mpr hLU'] at hfull
  exact hfull

run_cmd recordBoundary "ACTUAL_ORIGINAL_GENERAL_CORE_FULL_AXIS_H1_DATA_END"

#print axioms actual_raw_original_general_core_full_axis_first_derivative_L2

end ActualGeneralTensorCoverGeometry

section ActualOriginalGraphApproximation

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

/-- A genuine full-cover smooth cutoff extends a locally smooth coefficient
by zero, without asserting smoothness of the original angle map on the axis. -/
theorem full_cover_smooth_cutoff_local_coefficient
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (Model 4)) (hU : IsOpen U) (f : Model 4 → F) (hf : ContDiffOn ℝ ∞ f U)
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchic : HasCompactSupport chi)
    (hchiU : tsupport chi ⊆ U) :
    ContDiff ℝ ∞ (fun x => chi x • f x) ∧ HasCompactSupport (fun x => chi x • f x) ∧
      tsupport (fun x => chi x • f x) ⊆ tsupport chi := by
  have hs := tsupport_smul_subset_left chi f
  refine ⟨?_,hchic.of_isClosed_subset (isClosed_tsupport _) hs,hs⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport chi
  · exact hchi.contDiffAt.smul ((hf x (hchiU hx)).contDiffAt (hU.mem_nhds (hchiU hx)))
  · have hzero : (fun y => chi y • f y) =ᶠ[𝓝 x] (fun _ => (0 : F)) := by
      filter_upwards [(isClosed_tsupport chi).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

theorem full_cover_smooth_compact_first_jet_L2
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Model 4 → F) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    MemLp f (2 : ℝ≥0∞) (volume : Measure (Model 4)) ∧ ∀ i : Fin 4,
      MemLp (fun x => fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 volume := by
  refine ⟨hf.continuous.memLp_of_hasCompactSupport hfc,?_⟩
  intro i
  exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hfc.fderiv_apply ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i))

/-- The exact deleted weak gradient required by AGY12 follows from the actual
ordinary derivative of a smooth compact original matrix coefficient. -/
theorem full_cover_matrix_smooth_compact_weak_gradient
    (U : Set (Model 4)) (u : Model 4 → FullCoverMatrix)
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    fullCoverDeletedWeakGradient U u
      (fun i x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  intro i phi hphi hphic _
  obtain ⟨huLp,hduLp⟩ := full_cover_smooth_compact_first_jet_L2 u hu huc
  obtain ⟨hpLp,hdpLp⟩ := full_cover_smooth_compact_first_jet_L2 phi hphi hphic
  have hpg := original_cover_integrable_inner_of_memLp hpLp (hduLp i)
  have hgp := original_cover_integrable_inner_of_memLp (hdpLp i) huLp
  have hpu := original_cover_integrable_inner_of_memLp hpLp huLp
  let B : FullCoverMatrix →L[ℝ] FullCoverMatrix →L[ℝ] ℂ :=
    (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := FullCoverMatrix)).toContinuousLinearMap
  refine ⟨hpg,hgp,?_⟩
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := B) hgp hpg hpu
    (fun x _ => hphi.differentiable (by simp) x)
    (fun x _ => hu.differentiable (by simp) x)

theorem full_cover_adjoint_smooth_compact_weak_gradient
    (U : Set (Model 4)) (u : Model 4 → ASDAdjoint.AdjointModel)
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    fullCoverDeletedWeakGradient U (fun x => originalAdjointMatrixRead (u x))
      (fun i x => originalAdjointMatrixRead (fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i))) := by
  have hm := full_cover_matrix_smooth_compact_weak_gradient U (fun x => originalAdjointMatrixRead (u x))
    (originalAdjointMatrixRead.contDiff.comp hu) (huc.comp_left (map_zero originalAdjointMatrixRead))
  have hder (i : Fin 4) (x : Model 4) :
      fderiv ℝ (fun y => originalAdjointMatrixRead (u y)) x (EuclideanSpace.basisFun (Fin 4) ℝ i) =
        originalAdjointMatrixRead (fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
    have he := (originalAdjointMatrixRead.hasFDerivAt.comp x
      ((hu.differentiable (by simp) x).hasFDerivAt)).fderiv
    simpa only [Function.comp_def,ContinuousLinearMap.comp_apply] using
      congrArg (fun L : Model 4 →L[ℝ] FullCoverMatrix => L (EuclideanSpace.basisFun (Fin 4) ℝ i)) he
  simpa only [fullCoverDeletedWeakGradient,hder] using hm

run_cmd recordBoundary "ACTUAL_ORIGINAL_SMOOTH_COMPACT_FULL_COVER_WEAK_GRADIENT_END"

#print axioms full_cover_smooth_cutoff_local_coefficient
#print axioms full_cover_matrix_smooth_compact_weak_gradient
#print axioms full_cover_adjoint_smooth_compact_weak_gradient

/-- Direct AGY12 application to the actual compact adjoint coefficient and
its actual derivatives, with the original adjoint range recovered exactly. -/
theorem full_cover_adjoint_smooth_compact_axis_approximation
    (U : Set (Model 4)) (hU : IsOpen U)
    (rho : Model 4 → ℝ) (hrho : ContDiff ℝ ∞ rho) (hrhop : ∀ x ∈ U, 0 < rho x)
    (K : Set (Model 4)) (hK : IsCompact K) (hKU : K ⊆ U)
    (u : Model 4 → ASDAdjoint.AdjointModel) (hu : ContDiff ℝ ∞ u) (huK : tsupport u ⊆ K) :
    let mu := ((volume : Measure (Model 4)).withDensity fun x => ENNReal.ofReal (rho x)).restrict U
    ∃ (L : Set (Model 4)) (theta : ℕ → Model 4 → ASDAdjoint.AdjointModel),
      IsCompact L ∧ K ⊆ L ∧ L ⊆ U ∧
      mu {z | ASDGeometry.normalProjection z = 0} = 0 ∧ MemLp u 2 mu ∧
      (∀ i : Fin 4, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
      (∀ n, ContDiff ℝ ∞ (theta n) ∧ HasCompactSupport (theta n) ∧
        tsupport (theta n) ⊆ L ∧ tsupport (theta n) ⊆ U \ {z | ASDGeometry.normalProjection z = 0} ∧
        MemLp (theta n) 2 mu ∧ ∀ i : Fin 4,
          MemLp (fun x => fderiv ℝ (theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
      Tendsto (fun n => eLpNorm (fun x => theta n x - u x) 2 mu) atTop (𝓝 0) ∧
      ∀ i : Fin 4, Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
          fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) atTop (𝓝 0) := by
  dsimp only
  let Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}
  let mu := ((volume : Measure (Model 4)).withDensity fun x => ENNReal.ofReal (rho x)).restrict U
  let g := fun (i : Fin 4) x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)
  let um := fun x => originalAdjointMatrixRead (u x)
  let gm := fun i x => originalAdjointMatrixRead (g i x)
  have huc : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport _) huK
  obtain ⟨huLp,hgLp⟩ := full_cover_smooth_compact_first_jet_L2 u hu huc
  have hweak := full_cover_adjoint_smooth_compact_weak_gradient (U \ Z) u hu huc
  have hsu : Function.support um ⊆ K :=
    ((subset_closure : Function.support um ⊆ tsupport um).trans
      (tsupport_comp_subset (map_zero originalAdjointMatrixRead) u)).trans huK
  have hsg (i : Fin 4) : Function.support (gm i) ⊆ K :=
    ((subset_closure : Function.support (gm i) ⊆ tsupport (gm i)).trans
      ((tsupport_comp_subset (map_zero originalAdjointMatrixRead) (g i)).trans
        (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i)))).trans huK
  obtain ⟨L,psi,hL,hKL,hLU,haxis,hum,hgm,_,hpsi,hv,hd,_⟩ :=
    OriginalAxisASDWeakAdjointDomain.compact_maximal_first_weak_graph_has_deleted_axis_smooth_core
      actualFullCoverSplit U rho hU hrho.continuous.measurable hrho.continuous.continuousOn hrhop
      K hK hKU um gm hsu hsg
      (originalAdjointMatrixRead.comp_memLp' huLp)
      (fun i => originalAdjointMatrixRead.comp_memLp' (hgLp i))
      (by
        intro i phi hp hc hs
        have hs' : tsupport phi ⊆ U \ Z := by
          simpa only [Z,actual_full_cover_split_normal_zero_iff] using hs
        simpa only [um,gm,g,S4StereographicMetric.basis,EuclideanSpace.basisFun_apply] using hweak i phi hp hc hs')
      (fun (_ : Fin 4) (_ : Model 4) => (0 : FullCoverMatrix →L[ℝ] FullCoverMatrix))
      (fun _ : Model 4 => (0 : FullCoverMatrix →L[ℝ] FullCoverMatrix))
      (fun _ => continuousOn_const) continuousOn_const
  have hpsi' (n : ℕ) : ContDiff ℝ ∞ (psi n) ∧ HasCompactSupport (psi n) ∧
      tsupport (psi n) ⊆ L ∧ tsupport (psi n) ⊆ U \ Z ∧ MemLp (psi n) 2 mu ∧
      ∀ i : Fin 4, MemLp (fun x => fderiv ℝ (psi n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu := by
    obtain ⟨hs,hc,hLsub,hUsub,hlp,hglp,_⟩ := hpsi n
    refine ⟨hs,hc,hLsub,?_,hlp,?_⟩
    · simpa only [Z,actual_full_cover_split_normal_zero_iff] using hUsub
    · intro i
      simpa only [S4StereographicMetric.basis,EuclideanSpace.basisFun_apply] using hglp i
  have hd' (i : Fin 4) : Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (psi n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) - gm i x) 2 mu)
      atTop (𝓝 0) := by
    simpa only [S4StereographicMetric.basis,EuclideanSpace.basisFun_apply] using hd i
  obtain ⟨htheta,hval,hder⟩ := original_adjoint_range_preserves_smooth_first_jet_approximation mu u g psi hum hgm
    (fun n => ⟨(hpsi' n).1,(hpsi' n).2.1,(hpsi' n).2.2.2.2.1,(hpsi' n).2.2.2.2.2⟩) hv hd'
  refine ⟨L,(fun n x => originalAdjointMatrixReturn (psi n x)),hL,hKL,hLU,?_,?_,?_,?_,hval,hder⟩
  · simpa only [actual_full_cover_split_normal_zero_iff] using haxis
  · simpa only [Function.comp_def,um,original_adjoint_matrix_return_read] using
      originalAdjointMatrixReturn.comp_memLp' hum
  · intro i
    simpa only [Function.comp_def,gm,g,original_adjoint_matrix_return_read] using
      originalAdjointMatrixReturn.comp_memLp' (hgm i)
  · intro n
    obtain ⟨hs,hc,hsub,hlp,hglp⟩ := htheta n
    exact ⟨hs,hc,hsub.trans (hpsi' n).2.2.1,hsub.trans (hpsi' n).2.2.2.1,hlp,hglp⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_ADJOINT_COMPACT_FULL_AXIS_GRAPH_APPROXIMATION_END"

#print axioms full_cover_adjoint_smooth_compact_axis_approximation

/-- Actual original core components, localized inside their genuine full
cover source, have deleted-axis smooth adjoint approximants in the SAME
normalized physical density, with all four original ordinary derivatives. -/
theorem actual_original_core_local_component_has_axis_deleted_approximants
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchic : HasCompactSupport chi)
    (hchiU : tsupport chi ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (beta : Fin p → Fin 4) :
    let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
    let mu := ((volume : Measure (Model 4)).withDensity fun z => ENNReal.ofReal
      (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z)).restrict U
    let u := fun z => chi z • originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val
      (a.property s) z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j))
    ∃ (L : Set (Model 4)) (theta : ℕ → Model 4 → ASDAdjoint.AdjointModel),
      IsCompact L ∧ tsupport chi ⊆ L ∧ L ⊆ U ∧
      mu {z | ASDGeometry.normalProjection z = 0} = 0 ∧ MemLp u 2 mu ∧
      (∀ i : Fin 4, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
      (∀ n, ContDiff ℝ ∞ (theta n) ∧ HasCompactSupport (theta n) ∧
        tsupport (theta n) ⊆ L ∧ tsupport (theta n) ⊆ U \ {z | ASDGeometry.normalProjection z = 0} ∧
        MemLp (theta n) 2 mu ∧ ∀ i : Fin 4,
          MemLp (fun x => fderiv ℝ (theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
      Tendsto (fun n => eLpNorm (fun x => theta n x - u x) 2 mu) atTop (𝓝 0) ∧
      ∀ i : Fin 4, Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
          fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) atTop (𝓝 0) := by
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let F := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s)
  let v := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (beta j)
  let f := fun z => F z v
  let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  have hf : ContDiffOn ℝ ∞ f U := by
    have he := (actualFixedTensorEvaluation p v).contDiff.comp_contDiffOn
      (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p a.val.val (a.property s))
    simpa only [actualFixedTensorEvaluation,ContinuousMultilinearMap.apply_apply,Function.comp_def,f,F,U] using he
  obtain ⟨hu,_,hsupp⟩ := full_cover_smooth_cutoff_local_coefficient U hU f hf chi hchi hchic hchiU
  exact full_cover_adjoint_smooth_compact_axis_approximation U hU rho
    (actual_normalized_cover_density_smooth nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s))
    (fun x _ => actual_normalized_cover_density_pos nu hGeom.metric.1 _ _ x)
    (tsupport chi) hchic hchiU (fun z => chi z • f z) hu hsupp

run_cmd recordBoundary "ACTUAL_ORIGINAL_CORE_SAME_DENSITY_AXIS_DELETED_APPROXIMANTS_END"

#print axioms actual_original_core_local_component_has_axis_deleted_approximants

/-- Literal coordinate monomial for the ORIGINAL Euclidean covering frame. -/
def fullCoverCoordinateMonomial (p : ℕ) (alpha : Fin p → Fin 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin p) ℝ).compContinuousLinearMap
    (fun j => EuclideanSpace.proj (𝕜 := ℝ) (alpha j))

def fullCoverTensorReconstruct {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) : ((Fin p → Fin 4) → F) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F :=
  ∑ alpha : Fin p → Fin 4,
    (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin p => Model 4) F
      (fullCoverCoordinateMonomial p alpha)).comp (ContinuousLinearMap.proj alpha)

theorem full_cover_tensor_reconstruct_apply
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (a : (Fin p → Fin 4) → F) (w : Fin p → Model 4) :
    fullCoverTensorReconstruct p a w = ∑ alpha : Fin p → Fin 4,
      (∏ j, w j (alpha j)) • a alpha := by
  simp [fullCoverTensorReconstruct,fullCoverCoordinateMonomial]

theorem full_cover_tensor_reconstruct_exact
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) :
    fullCoverTensorReconstruct p
      (fun alpha => T (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (alpha j))) = T := by
  apply ContinuousMultilinearMap.ext
  intro w
  rw [full_cover_tensor_reconstruct_apply]
  simpa only [EuclideanSpace.basisFun_repr] using
    (actual_tensor_orthonormal_expansion (EuclideanSpace.basisFun (Fin 4) ℝ) T w).symm

theorem full_cover_tensor_reconstruct_smul_exact
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) (c : ℝ) :
    fullCoverTensorReconstruct p
      (fun alpha => c • T (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (alpha j))) = c • T := by
  change fullCoverTensorReconstruct p
    (c • (fun alpha => T (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (alpha j)))) = _
  rw [map_smul,full_cover_tensor_reconstruct_exact]

theorem full_cover_tensor_reconstruct_smooth
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (a : (Fin p → Fin 4) → Model 4 → F)
    (ha : ∀ alpha, ContDiff ℝ ∞ (a alpha)) :
    ContDiff ℝ ∞ (fun z => fullCoverTensorReconstruct p (fun alpha => a alpha z)) := by
  simpa only [Function.comp_def] using
    (fullCoverTensorReconstruct (F := F) p).contDiff.comp (contDiff_pi.mpr ha)

theorem full_cover_tensor_reconstruct_fderiv
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (a : (Fin p → Fin 4) → Model 4 → F) (x w : Model 4)
    (ha : ∀ alpha, DifferentiableAt ℝ (a alpha) x) :
    fderiv ℝ (fun z => fullCoverTensorReconstruct p (fun alpha => a alpha z)) x w =
      fullCoverTensorReconstruct p (fun alpha => fderiv ℝ (a alpha) x w) := by
  have hd : HasFDerivAt (fun z => fun alpha => a alpha z)
      (ContinuousLinearMap.pi (fun alpha => fderiv ℝ (a alpha) x)) x :=
    hasFDerivAt_pi.mpr (fun alpha => (ha alpha).hasFDerivAt)
  have he := ((fullCoverTensorReconstruct p).hasFDerivAt.comp x hd).fderiv
  have hv := congrArg (fun L => L w) he
  change fderiv ℝ (fun z => fullCoverTensorReconstruct p (fun alpha => a alpha z)) x w =
    fullCoverTensorReconstruct p (fun alpha => fderiv ℝ (a alpha) x w) at hv
  exact hv

theorem full_cover_tensor_reconstruct_tsupport
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (a : (Fin p → Fin 4) → Model 4 → F)
    (K : Set (Model 4)) (hK : IsClosed K) (ha : ∀ alpha, tsupport (a alpha) ⊆ K) :
    tsupport (fun z => fullCoverTensorReconstruct p (fun alpha => a alpha z)) ⊆ K := by
  apply closure_minimal ?_ hK
  intro z hz
  by_contra hn
  apply hz
  have he : (fun alpha => a alpha z) = 0 := by
    funext alpha
    exact image_eq_zero_of_notMem_tsupport (fun h => hn (ha alpha h))
  change fullCoverTensorReconstruct p (fun alpha => a alpha z) = 0
  rw [he,map_zero]

run_cmd recordBoundary "ACTUAL_FULL_COVER_TENSOR_RECONSTRUCTION_END"

#print axioms full_cover_tensor_reconstruct_exact
#print axioms full_cover_tensor_reconstruct_fderiv
#print axioms full_cover_tensor_reconstruct_tsupport

theorem full_cover_clm_L2_tendsto_zero
    {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (mu : Measure (Model 4)) (f : ℕ → Model 4 → E)
    (hf : ∀ n, AEStronglyMeasurable (f n) mu)
    (ht : Tendsto (fun n => eLpNorm (f n) 2 mu) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => L (f n x)) 2 mu) atTop (𝓝 0) := by
  have hb (n : ℕ) : eLpNorm (fun x => L (f n x)) 2 mu ≤ ENNReal.ofReal ‖L‖ * eLpNorm (f n) 2 mu :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (L.continuous.comp_aestronglyMeasurable (hf n))
      (Eventually.of_forall fun x => L.le_opNorm (f n x)) 2
  have hupper : Tendsto (fun n => ENNReal.ofReal ‖L‖ * eLpNorm (f n) 2 mu) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ => zero_le) hb

theorem full_cover_finite_clm_L2_tendsto_zero
    {I : Type*} [Fintype I] {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure (Model 4)) (L : I → E →L[ℝ] F) (f : I → ℕ → Model 4 → E)
    (hf : ∀ i n, AEStronglyMeasurable (f i n) mu)
    (ht : ∀ i, Tendsto (fun n => eLpNorm (f i n) 2 mu) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => ∑ i, L i (f i n x)) 2 mu) atTop (𝓝 0) := by
  have hterm (i : I) := full_cover_clm_L2_tendsto_zero (L i) mu (f i) (hf i) (ht i)
  have hupper : Tendsto (fun n => ∑ i, eLpNorm (fun x => L i (f i n x)) 2 mu) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hterm i)
  have hb (n : ℕ) : eLpNorm (fun x => ∑ i, L i (f i n x)) 2 mu ≤
      ∑ i, eLpNorm (fun x => L i (f i n x)) 2 mu := by
    have he := eLpNorm_sum_le
      (μ := mu) (f := fun i x => L i (f i n x)) (s := Finset.univ) (by norm_num : 1 ≤ (2 : ℝ≥0∞))
    have hsum : (∑ i : I, fun x => L i (f i n x)) = (fun x => ∑ i : I, L i (f i n x)) := by
      funext x
      simp only [Finset.sum_apply]
    rw [hsum] at he
    exact he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ => zero_le) hb

theorem full_cover_tensor_reconstruct_coefficient_sum
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (a : (Fin p → Fin 4) → F) :
    fullCoverTensorReconstruct p a = ∑ alpha : Fin p → Fin 4,
      ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin p => Model 4) F
        (fullCoverCoordinateMonomial p alpha) (a alpha) := by
  simp [fullCoverTensorReconstruct]

theorem full_cover_tensor_reconstruct_sub_coefficients
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (a b : (Fin p → Fin 4) → F) :
    fullCoverTensorReconstruct p a - fullCoverTensorReconstruct p b =
      ∑ alpha : Fin p → Fin 4,
        ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin p => Model 4) F
          (fullCoverCoordinateMonomial p alpha) (a alpha - b alpha) := by
  rw [← map_sub,full_cover_tensor_reconstruct_coefficient_sum]
  rfl

theorem full_cover_tensor_reconstruct_L2_convergence
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (mu : Measure (Model 4))
    (a : (Fin p → Fin 4) → ℕ → Model 4 → F) (b : (Fin p → Fin 4) → Model 4 → F)
    (ha : ∀ alpha n, MemLp (a alpha n) 2 mu) (hb : ∀ alpha, MemLp (b alpha) 2 mu)
    (hv : ∀ alpha, Tendsto (fun n => eLpNorm (fun x => a alpha n x - b alpha x) 2 mu) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x =>
      fullCoverTensorReconstruct p (fun alpha => a alpha n x) -
        fullCoverTensorReconstruct p (fun alpha => b alpha x)) 2 mu) atTop (𝓝 0) := by
  have ht := full_cover_finite_clm_L2_tendsto_zero mu
    (fun alpha => ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin p => Model 4) F
      (fullCoverCoordinateMonomial p alpha))
    (fun alpha n x => a alpha n x - b alpha x)
    (fun alpha n => (ha alpha n).aestronglyMeasurable.sub (hb alpha).aestronglyMeasurable) hv
  simpa only [full_cover_tensor_reconstruct_sub_coefficients] using ht

run_cmd recordBoundary "ACTUAL_FULL_COVER_TENSOR_RECONSTRUCTION_L2_CONVERGENCE_END"

#print axioms full_cover_tensor_reconstruct_L2_convergence

set_option maxHeartbeats 500000 in
theorem full_cover_tensor_reconstruct_memLp
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (mu : Measure (Model 4)) (a : (Fin p → Fin 4) → Model 4 → F)
    (ha : ∀ alpha, MemLp (a alpha) 2 mu) :
    MemLp (fun x => fullCoverTensorReconstruct p (fun alpha => a alpha x)) 2 mu := by
  let _ : PseudoMetricSpace (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) :=
    ContinuousMultilinearMap.instPseudoMetricSpace
  let L := fun alpha : Fin p → Fin 4 =>
    ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin p => Model 4) F
      (fullCoverCoordinateMonomial p alpha)
  have hbound : MemLp (fun x => ∑ alpha : Fin p → Fin 4, ‖L alpha‖ * ‖a alpha x‖) 2 mu :=
    memLp_finsetSum Finset.univ (fun alpha _ => (ha alpha).norm.const_mul ‖L alpha‖)
  have hmeas : AEStronglyMeasurable (fun x => ∑ alpha : Fin p → Fin 4, L alpha (a alpha x)) mu :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ (fun alpha _ =>
      (L alpha).continuous.comp_aestronglyMeasurable (ha alpha).aestronglyMeasurable)
  simp only [full_cover_tensor_reconstruct_coefficient_sum]
  apply hbound.mono' hmeas
  exact Filter.Eventually.of_forall (fun x => (norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun alpha _ => (L alpha).le_opNorm (a alpha x))))

/-- Reconstruction transports the actual componentwise H1 approximation,
including ordinary derivatives, to the full multilinear covering tensor. -/
theorem full_cover_tensor_reconstruction_preserves_H1_approximation
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (mu : Measure (Model 4))
    (a : (Fin p → Fin 4) → ℕ → Model 4 → F) (b : (Fin p → Fin 4) → Model 4 → F)
    (has : ∀ alpha n, ContDiff ℝ ∞ (a alpha n)) (hbs : ∀ alpha, ContDiff ℝ ∞ (b alpha))
    (ha : ∀ alpha n, MemLp (a alpha n) 2 mu) (hb : ∀ alpha, MemLp (b alpha) 2 mu)
    (hda : ∀ alpha n i, MemLp
      (fun x => fderiv ℝ (a alpha n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu)
    (hdb : ∀ alpha i, MemLp
      (fun x => fderiv ℝ (b alpha) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu)
    (hv : ∀ alpha, Tendsto (fun n => eLpNorm (fun x => a alpha n x - b alpha x) 2 mu) atTop (𝓝 0))
    (hd : ∀ alpha i, Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (a alpha n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
        fderiv ℝ (b alpha) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) atTop (𝓝 0)) :
    let theta := fun n x => fullCoverTensorReconstruct p (fun alpha => a alpha n x)
    let u := fun x => fullCoverTensorReconstruct p (fun alpha => b alpha x)
    (∀ n, ContDiff ℝ ∞ (theta n) ∧ MemLp (theta n) 2 mu ∧ ∀ i : Fin 4,
      MemLp (fun x => fderiv ℝ (theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
    MemLp u 2 mu ∧
    (∀ i : Fin 4, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
    Tendsto (fun n => eLpNorm (fun x => theta n x - u x) 2 mu) atTop (𝓝 0) ∧
    ∀ i : Fin 4, Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
        fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) atTop (𝓝 0) := by
  dsimp only
  have hDa (n : ℕ) (x : Model 4) (i : Fin 4) :
      fderiv ℝ (fun z => fullCoverTensorReconstruct p (fun alpha => a alpha n z)) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      fullCoverTensorReconstruct p (fun alpha => fderiv ℝ (a alpha n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) :=
    full_cover_tensor_reconstruct_fderiv p (fun alpha => a alpha n) x _
      (fun alpha => (has alpha n).differentiable (by simp) x)
  have hDb (x : Model 4) (i : Fin 4) :
      fderiv ℝ (fun z => fullCoverTensorReconstruct p (fun alpha => b alpha z)) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      fullCoverTensorReconstruct p (fun alpha => fderiv ℝ (b alpha) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) :=
    full_cover_tensor_reconstruct_fderiv p b x _ (fun alpha => (hbs alpha).differentiable (by simp) x)
  refine ⟨?_,full_cover_tensor_reconstruct_memLp p mu b hb,?_,
    full_cover_tensor_reconstruct_L2_convergence p mu a b ha hb hv,?_⟩
  · intro n
    refine ⟨full_cover_tensor_reconstruct_smooth p (fun alpha => a alpha n) (fun alpha => has alpha n),
      full_cover_tensor_reconstruct_memLp p mu (fun alpha => a alpha n) (fun alpha => ha alpha n),?_⟩
    intro i
    simpa only [hDa] using full_cover_tensor_reconstruct_memLp p mu
      (fun alpha x => fderiv ℝ (a alpha n) x (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (fun alpha => hda alpha n i)
  · intro i
    simpa only [hDb] using full_cover_tensor_reconstruct_memLp p mu
      (fun alpha x => fderiv ℝ (b alpha) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) (fun alpha => hdb alpha i)
  · intro i
    have he := full_cover_tensor_reconstruct_L2_convergence p mu
      (fun alpha n x => fderiv ℝ (a alpha n) x (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (fun alpha x => fderiv ℝ (b alpha) x (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (fun alpha n => hda alpha n i) (fun alpha => hdb alpha i) (fun alpha => hd alpha i)
    simpa only [hDa,hDb] using he

run_cmd recordBoundary "ACTUAL_FULL_COVER_TENSOR_H1_APPROXIMATION_RECONSTRUCTION_END"

#print axioms full_cover_tensor_reconstruction_preserves_H1_approximation

/-- Reassemble the actual AGY12 component approximants into full multilinear
tensors, converging with all four ordinary derivatives to the ORIGINAL
localized core tensor in the original physical cover density. -/
theorem actual_original_core_local_tensor_has_axis_deleted_approximants
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchic : HasCompactSupport chi)
    (hchiU : tsupport chi ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
    let mu := ((volume : Measure (Model 4)).withDensity fun z => ENNReal.ofReal
      (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z)).restrict U
    let u := fun z => chi z • originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s) z
    ∃ (L : Set (Model 4))
      (Theta : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel),
      IsCompact L ∧ tsupport chi ⊆ L ∧ L ⊆ U ∧
      mu {z | ASDGeometry.normalProjection z = 0} = 0 ∧ MemLp u 2 mu ∧
      (∀ i : Fin 4, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
      (∀ n, ContDiff ℝ ∞ (Theta n) ∧ HasCompactSupport (Theta n) ∧
        tsupport (Theta n) ⊆ L ∧ tsupport (Theta n) ⊆ U \ {z | ASDGeometry.normalProjection z = 0} ∧
        MemLp (Theta n) 2 mu ∧ ∀ i : Fin 4,
          MemLp (fun x => fderiv ℝ (Theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
      Tendsto (fun n => eLpNorm (fun x => Theta n x - u x) 2 mu) atTop (𝓝 0) ∧
      ∀ i : Fin 4, Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (Theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
          fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) atTop (𝓝 0) := by
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let mu := ((volume : Measure (Model 4)).withDensity fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z)).restrict U
  let F := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s)
  let b := fun (alpha : Fin p → Fin 4) z => chi z • F z
    (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (alpha j))
  have hbs (alpha : Fin p → Fin 4) : ContDiff ℝ ∞ (b alpha) := by
    let v := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (alpha j)
    have hf : ContDiffOn ℝ ∞ (fun z => F z v) U := by
      have he := (actualFixedTensorEvaluation p v).contDiff.comp_contDiffOn
        (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p a.val.val (a.property s))
      simpa only [actualFixedTensorEvaluation,ContinuousMultilinearMap.apply_apply,Function.comp_def,F,U] using he
    exact (full_cover_smooth_cutoff_local_coefficient U
      (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart)
      (fun z => F z v) hf chi hchi hchic hchiU).1
  have happ (alpha : Fin p → Fin 4) :=
    actual_original_core_local_component_has_axis_deleted_approximants S hGeom s p k a chi hchi hchic hchiU alpha
  choose L theta hL hKL hLU haxis hb hdb htheta hv hd using happ
  obtain ⟨hT,huT,hduT,hvT,hdT⟩ := full_cover_tensor_reconstruction_preserves_H1_approximation p mu theta b
    (fun alpha n => (htheta alpha n).1) hbs
    (fun alpha n => (htheta alpha n).2.2.2.2.1) hb
    (fun alpha n => (htheta alpha n).2.2.2.2.2)
    (fun alpha => hdb alpha) hv hd
  let Kc := ⋃ alpha : Fin p → Fin 4, L alpha
  let Theta := fun n z => fullCoverTensorReconstruct p (fun alpha => theta alpha n z)
  have hKc : IsCompact Kc := isCompact_iUnion hL
  have hchiK : tsupport chi ⊆ Kc := by
    intro x hx
    exact mem_iUnion.mpr ⟨(0 : Fin p → Fin 4),hKL 0 hx⟩
  have hKU : Kc ⊆ U := iUnion_subset hLU
  have hsource : (fun x => fullCoverTensorReconstruct p (fun alpha => b alpha x)) =
      (fun x => chi x • F x) := by
    funext x
    exact full_cover_tensor_reconstruct_smul_exact p (F x) (chi x)
  rw [hsource] at huT hduT hvT hdT
  refine ⟨Kc,Theta,hKc,hchiK,hKU,haxis 0,huT,hduT,?_,hvT,hdT⟩
  intro n
  have hsup : tsupport (Theta n) ⊆ Kc := full_cover_tensor_reconstruct_tsupport p
    (fun alpha => theta alpha n) Kc hKc.isClosed (fun alpha x hx =>
      mem_iUnion.mpr ⟨alpha,(htheta alpha n).2.2.1 hx⟩)
  let Ks := ⋃ alpha : Fin p → Fin 4, tsupport (theta alpha n)
  have hKs : IsClosed Ks := isClosed_iUnion_of_finite (fun alpha => isClosed_tsupport (theta alpha n))
  have hsup' : tsupport (Theta n) ⊆ Ks := full_cover_tensor_reconstruct_tsupport p
    (fun alpha => theta alpha n) Ks hKs (fun alpha x hx => mem_iUnion.mpr ⟨alpha,hx⟩)
  have hdel : tsupport (Theta n) ⊆ U \ {z | ASDGeometry.normalProjection z = 0} :=
    hsup'.trans (iUnion_subset fun alpha => (htheta alpha n).2.2.2.1)
  exact ⟨(hT n).1,hKc.of_isClosed_subset (isClosed_tsupport _) hsup,hsup,hdel,(hT n).2.1,(hT n).2.2⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_CORE_WHOLE_TENSOR_AXIS_DELETED_H1_APPROXIMATION_END"

#print axioms actual_original_core_local_tensor_has_axis_deleted_approximants

end ActualOriginalGraphApproximation

section ActualFiniteDeckCoverAction

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

open KnotHolonomy.Dots.Development.SingularAnalysis

/-- The literal original normal-plane rotation on the same four covering
coordinates, bundled as a genuine real linear isometric equivalence. -/
def actualNormalDeckRotation (c : Circle) : Model 4 ≃ₗᵢ[ℝ] Model 4 :=
  actualFullRealCoverSplit.trans
    (((LinearIsometryEquiv.refl ℝ (Model 2)).withLpProdCongr 2
      (CompatibleCover.normalRotation c)).trans actualFullRealCoverSplit.symm)

theorem actual_tangential_and_normal_sum_projections (z : Model 4) (w : Model 2) :
    actualTangentialCoordinateProjection (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion w) =
      actualTangentialCoordinateProjection z ∧
    ASDGeometry.normalProjection (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion w) = w := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [actualTangentialCoordinateProjection,ASDGeometry.tangentialProjection,ASDGeometry.normalProjection,
      ASDGeometry.normalInclusion,ContinuousLinearMap.smulRight_apply,EuclideanSpace.inner_single_left]

theorem actual_normal_deck_rotation_projections (c : Circle) (z : Model 4) :
    actualTangentialCoordinateProjection (actualNormalDeckRotation c z) = actualTangentialCoordinateProjection z ∧
    ASDGeometry.normalProjection (actualNormalDeckRotation c z) =
      CompatibleCover.normalRotation c (ASDGeometry.normalProjection z) := by
  have he : actualNormalDeckRotation c z = actualFullRealCoverSplit.symm (WithLp.toLp 2
      (actualTangentialCoordinateProjection z,CompatibleCover.normalRotation c (ASDGeometry.normalProjection z))) := by
    change actualFullRealCoverSplit.symm
      (((LinearIsometryEquiv.refl ℝ (Model 2)).withLpProdCongr 2 (CompatibleCover.normalRotation c))
        (actualFullRealCoverSplit z)) = _
    rw [actual_full_real_cover_split_apply]
    rfl
  simpa only [he] using actual_full_real_cover_split_symm_apply
    (actualTangentialCoordinateProjection z,CompatibleCover.normalRotation c (ASDGeometry.normalProjection z))

theorem actual_normal_deck_rotation_value (c : Circle) (z : Model 4) :
    actualNormalDeckRotation c z = ASDGeometry.tangentialProjection z +
      ASDGeometry.normalInclusion (CompatibleCover.normalRotation c (ASDGeometry.normalProjection z)) := by
  have hl := actual_normal_deck_rotation_projections c z
  have hr := actual_tangential_and_normal_sum_projections z
    (CompatibleCover.normalRotation c (ASDGeometry.normalProjection z))
  apply actualFullRealCoverSplit.injective
  simp only [actual_full_real_cover_split_apply,hl.1,hl.2,hr.1,hr.2]

theorem actual_normal_deck_rotation_one (z : Model 4) : actualNormalDeckRotation 1 z = z := by
  have h := actual_normal_deck_rotation_projections 1 z
  apply actualFullRealCoverSplit.injective
  simp only [actual_full_real_cover_split_apply,h.1,h.2,CompatibleCover.normalRotation_one]

theorem actual_normal_deck_rotation_mul (c d : Circle) (z : Model 4) :
    actualNormalDeckRotation (c*d) z = actualNormalDeckRotation c (actualNormalDeckRotation d z) := by
  have hcd := actual_normal_deck_rotation_projections (c*d) z
  have hc := actual_normal_deck_rotation_projections c (actualNormalDeckRotation d z)
  have hd := actual_normal_deck_rotation_projections d z
  apply actualFullRealCoverSplit.injective
  simp only [actual_full_real_cover_split_apply,hcd.1,hcd.2,hc.1,hc.2,hd.1,hd.2,
    CompatibleCover.normalRotation_mul]

def actualNormalDeckAction : Circle →* (Model 4 ≃ₗᵢ[ℝ] Model 4) where
  toFun := actualNormalDeckRotation
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro z
    exact actual_normal_deck_rotation_one z
  map_mul' c d := by
    apply LinearIsometryEquiv.ext
    intro z
    exact actual_normal_deck_rotation_mul c d z

theorem actual_normal_deck_rotation_original (n : ℕ) (k : ℤ) (z : Model 4) :
    actualNormalDeckRotation (ASDAdjoint.deckCircle n k) z = ASDAdjoint.deckCoordinates n k z :=
  actual_normal_deck_rotation_value _ z

theorem actual_original_deck_coordinates_hasFDerivAt (n : ℕ) (k : ℤ) (z : Model 4) :
    HasFDerivAt (ASDAdjoint.deckCoordinates n k)
      (actualNormalDeckRotation (ASDAdjoint.deckCircle n k)).toContinuousLinearEquiv.toContinuousLinearMap z := by
  have he : ASDAdjoint.deckCoordinates n k = fun x => actualNormalDeckRotation (ASDAdjoint.deckCircle n k) x :=
    funext (fun x => (actual_normal_deck_rotation_original n k x).symm)
  rw [he]
  exact (actualNormalDeckRotation (ASDAdjoint.deckCircle n k)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt

theorem actual_normalized_cover_density_rotation_invariant
    (n : ℕ) (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (c : Circle) (z : Model 4) :
    actualNormalizedCoverDensity n b a (actualNormalDeckRotation c z) = actualNormalizedCoverDensity n b a z := by
  simp only [actualNormalizedCoverDensity,actual_cover_density_eq_surface,
    (actual_normal_deck_rotation_projections c z).1]

run_cmd recordBoundary "ACTUAL_ORIGINAL_FINITE_DECK_ROTATION_GEOMETRY_END"

#print axioms actual_normal_deck_rotation_original
#print axioms actual_original_deck_coordinates_hasFDerivAt
#print axioms actual_normalized_cover_density_rotation_invariant

theorem actual_deck_circle_zero (n : ℕ) : ASDAdjoint.deckCircle n 0 = 1 := by
  simp [ASDAdjoint.deckCircle]

theorem actual_deck_circle_add (n : ℕ) (k l : ℤ) :
    ASDAdjoint.deckCircle n (k+l) = ASDAdjoint.deckCircle n k * ASDAdjoint.deckCircle n l := by
  simp only [ASDAdjoint.deckCircle,Int.cast_add,mul_add,add_div,Circle.exp_add]

theorem actual_deck_circle_neg (n : ℕ) (k : ℤ) :
    ASDAdjoint.deckCircle n (-k) = (ASDAdjoint.deckCircle n k)⁻¹ := by
  simp [ASDAdjoint.deckCircle,neg_div]

theorem actual_deck_circle_order (n : ℕ) (hn : 0 < n) : ASDAdjoint.deckCircle n (n : ℤ) = 1 := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  simp [ASDAdjoint.deckCircle,hnr]

theorem actual_original_deck_coordinates_zero (n : ℕ) (z : Model 4) : ASDAdjoint.deckCoordinates n 0 z = z := by
  simp only [← actual_normal_deck_rotation_original,actual_deck_circle_zero,actual_normal_deck_rotation_one]

theorem actual_original_deck_coordinates_add (n : ℕ) (k l : ℤ) (z : Model 4) :
    ASDAdjoint.deckCoordinates n (k+l) z = ASDAdjoint.deckCoordinates n k (ASDAdjoint.deckCoordinates n l z) := by
  simp only [← actual_normal_deck_rotation_original,actual_deck_circle_add,actual_normal_deck_rotation_mul]

theorem actual_original_deck_coordinates_inverse (n : ℕ) (k : ℤ) (z : Model 4) :
    ASDAdjoint.deckCoordinates n (-k) (ASDAdjoint.deckCoordinates n k z) = z := by
  have he := actual_original_deck_coordinates_add n (-k) k z
  simpa only [neg_add_cancel,actual_original_deck_coordinates_zero] using he.symm

theorem actual_original_deck_source_preimage
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (k : ℤ) :
    (ASDAdjoint.deckCoordinates n k) ⁻¹' ASDGeometry.uniformizingSource G n C.chart =
      ASDGeometry.uniformizingSource G n C.chart := by
  ext z
  constructor
  · intro hz
    have he := C.deck_source (-k) (ASDAdjoint.deckCoordinates n k z) hz
    rwa [actual_original_deck_coordinates_inverse] at he
  · intro hz
    exact C.deck_source k z hz

/-- The same positive normalized physical density is invariant under the
literal actual deck rotation; no substitute measure is introduced. -/
theorem actual_normal_deck_rotation_cover_volume_preserving
    (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) (c : Circle) :
    MeasurePreserving (actualNormalDeckRotation c)
      ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (actualNormalizedCoverDensity n b a z)))
      ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (actualNormalizedCoverDensity n b a z))) := by
  have hmp := (actualNormalDeckRotation c).measurePreserving
  have hrho : Measurable (fun z => ENNReal.ofReal (actualNormalizedCoverDensity n b a z)) :=
    (actual_normalized_cover_density_smooth n b a ha).continuous.measurable.ennreal_ofReal
  refine ⟨hmp.measurable,?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF hmp.measurable]
  change (∫⁻ z, F (actualNormalDeckRotation c z)
      ∂(volume.withDensity fun z => ENNReal.ofReal (actualNormalizedCoverDensity n b a z))) =
    ∫⁻ z, F z ∂(volume.withDensity fun z => ENNReal.ofReal (actualNormalizedCoverDensity n b a z))
  rw [lintegral_withDensity_eq_lintegral_mul (volume : Measure (Model 4)) hrho
      (g := fun z => F (actualNormalDeckRotation c z)) (hF.comp hmp.measurable),
    lintegral_withDensity_eq_lintegral_mul (volume : Measure (Model 4)) hrho (g := F) hF]
  have he := hmp.lintegral_comp (hrho.mul hF)
  simpa only [Pi.mul_apply,actual_normalized_cover_density_rotation_invariant] using he

theorem actual_raw_original_deck_cover_measurePreserving
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (k : ℤ) :
    let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
    let mu := ((volume : Measure (Model 4)).withDensity fun z => ENNReal.ofReal
      (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z)).restrict U
    MeasurePreserving (ASDAdjoint.deckCoordinates nu k) mu mu := by
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have he := actual_normal_deck_rotation_cover_volume_preserving nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s) (ASDAdjoint.deckCircle nu k)
  have heq : (actualNormalDeckRotation (ASDAdjoint.deckCircle nu k) : Model 4 → Model 4) =
      ASDAdjoint.deckCoordinates nu k := funext (actual_normal_deck_rotation_original nu k)
  rw [heq] at he
  have hr := he.restrict_preimage (ASDGeometry.uniformizingSource_isOpen S.completion nu
    (S.atlas.charts s).chart).measurableSet
  rw [actual_original_deck_source_preimage S.bundle (S.atlas.charts s) k] at hr
  exact hr

run_cmd recordBoundary "ACTUAL_ORIGINAL_DECK_SAME_PHYSICAL_COVER_MEASURE_END"

#print axioms actual_original_deck_source_preimage
#print axioms actual_raw_original_deck_cover_measurePreserving



/-- The original integer deck circles, as one genuine group homomorphism. -/
def actualOriginalDeckCircleAction (n : ℕ) : Multiplicative ℤ →* Circle where
  toFun k := ASDAdjoint.deckCircle n k.toAdd
  map_one' := actual_deck_circle_zero n
  map_mul' k l := actual_deck_circle_add n k.toAdd l.toAdd

/-- The original chart isotropy, with its supplied values unchanged. -/
def actualOriginalIsotropyAction
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) :
    Multiplicative ℤ →* (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) where
  toFun k := C.isotropy k.toAdd
  map_one' := C.isotropy_zero
  map_mul' k l := by
    apply LinearIsometryEquiv.ext
    intro T
    exact C.isotropy_add k.toAdd l.toAdd T

/-- Both the actual coordinate and actual fiber actions are retained. -/
def actualOriginalJointDeckAction
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) :
    Multiplicative ℤ →* ((Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)) :=
  (actualNormalDeckAction.comp (actualOriginalDeckCircleAction n)).prod
    (actualOriginalIsotropyAction E C)

theorem actual_integer_deck_tag_pow (n : ℕ) :
    (Multiplicative.ofAdd (1 : ℤ)) ^ n = Multiplicative.ofAdd (n : ℤ) := by
  change n • (1 : ℤ) = (n : ℤ)
  simp

theorem actual_integer_deck_tag_zpow (k : ℤ) :
    (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k := by
  change k • (1 : ℤ) = k
  simp

theorem actual_original_joint_deck_generator_order
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) :
    (actualOriginalJointDeckAction E C (Multiplicative.ofAdd (1 : ℤ))) ^ n = 1 := by
  rw [← map_pow,actual_integer_deck_tag_pow]
  apply Prod.ext
  · change actualNormalDeckRotation (ASDAdjoint.deckCircle n (n : ℤ)) = 1
    rw [actual_deck_circle_order n C.positive_order]
    exact actualNormalDeckAction.map_one
  · change C.isotropy (n : ℤ) = 1
    apply LinearIsometryEquiv.ext
    intro T
    exact C.isotropy_order T

/-- The finite subgroup generated by the exact original pair of actions. -/
def actualOriginalFiniteDeckGroup
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) :=
  Subgroup.zpowers (actualOriginalJointDeckAction E C (Multiplicative.ofAdd (1 : ℤ)))

theorem actual_original_joint_deck_group_finite
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) : Finite (actualOriginalFiniteDeckGroup E C) := by
  exact finite_zpowers.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,C.positive_order,actual_original_joint_deck_generator_order E C⟩)

theorem actual_original_joint_deck_generator_zpow
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (k : ℤ) :
    (actualOriginalJointDeckAction E C (Multiplicative.ofAdd (1 : ℤ))) ^ k =
      actualOriginalJointDeckAction E C (Multiplicative.ofAdd k) := by
  rw [← map_zpow,actual_integer_deck_tag_zpow]

theorem actual_original_integer_deck_in_finite_group
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (k : ℤ) :
    actualOriginalJointDeckAction E C (Multiplicative.ofAdd k) ∈ actualOriginalFiniteDeckGroup E C := by
  rw [← actual_original_joint_deck_generator_zpow E C k]
  exact Subgroup.zpow_mem_zpowers _ k

theorem actual_original_finite_deck_has_integer_representative
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (g : actualOriginalFiniteDeckGroup E C) :
    ∃ k : ℤ, actualOriginalJointDeckAction E C (Multiplicative.ofAdd k) = g.val := by
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp g.property
  exact ⟨k,(actual_original_joint_deck_generator_zpow E C k).symm.trans hk⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_PAIR_DECK_GROUP_FINITE_END"

#print axioms actual_original_joint_deck_group_finite
#print axioms actual_original_integer_deck_in_finite_group
#print axioms actual_original_finite_deck_has_integer_representative

end ActualFiniteDeckCoverAction



section ActualDeckTensorAction

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance actualDeckTensorPseudoMetric (p : ℕ) :
    PseudoMetricSpace (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) :=
  ContinuousMultilinearMap.instPseudoMetricSpace

/-- Pullback of all covariant slots and the actual fiber rotation. -/
def fullCoverTensorDeckValue (p : ℕ)
    (g : (Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin p => Model 4)
      F F g.2.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin p => g.1.symm.toContinuousLinearEquiv.toContinuousLinearMap))

theorem full_cover_tensor_deck_value_apply (p : ℕ)
    (g : (Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (v : Fin p → Model 4) :
    fullCoverTensorDeckValue p g T v = g.2 (T (fun j => g.1.symm (v j))) := rfl

theorem full_cover_tensor_deck_value_norm (p : ℕ)
    (g : (Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) :
    ‖fullCoverTensorDeckValue p g T‖ = ‖T‖ := by
  exact (g.2.toLinearIsometry.norm_compContinuousMultilinearMap
    (T.compContinuousLinearMap (fun _ : Fin p => g.1.symm.toContinuousLinearEquiv.toContinuousLinearMap))).trans
      (T.norm_compContinuous_linearIsometryEquiv (fun _ : Fin p => g.1.symm))

theorem full_cover_tensor_deck_value_one (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) :
    fullCoverTensorDeckValue p 1 T = T := by
  ext v
  rfl

theorem full_cover_tensor_deck_value_mul (p : ℕ)
    (g h : (Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) :
    fullCoverTensorDeckValue p (g*h) T = fullCoverTensorDeckValue p g (fullCoverTensorDeckValue p h T) := by
  ext v
  rfl

/-- The action on covering tensor fields uses the same inverse base rotation. -/
def fullCoverTensorDeckTransform (p : ℕ)
    (g : (Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) :=
  fun x => fullCoverTensorDeckValue p g (f (g.1.symm x))

theorem full_cover_tensor_deck_transform_one (p : ℕ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) :
    fullCoverTensorDeckTransform p 1 f = f := by
  funext x
  exact full_cover_tensor_deck_value_one p (f x)

theorem full_cover_tensor_deck_transform_mul (p : ℕ)
    (g h : (Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) :
    fullCoverTensorDeckTransform p (g*h) f =
      fullCoverTensorDeckTransform p g (fullCoverTensorDeckTransform p h f) := by
  funext x
  exact full_cover_tensor_deck_value_mul p g h (f ((g*h).1.symm x))

theorem full_cover_tensor_deck_transform_smooth (p : ℕ)
    (g : (Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fullCoverTensorDeckTransform p g f) := by
  exact (fullCoverTensorDeckValue p g).contDiff.comp
    (hf.comp g.1.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)

theorem full_cover_tensor_deck_transform_fderiv (p : ℕ)
    (g : (Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (x w : Model 4) (hf : DifferentiableAt ℝ f (g.1.symm x)) :
    fderiv ℝ (fullCoverTensorDeckTransform p g f) x w =
      fullCoverTensorDeckValue p g (fderiv ℝ f (g.1.symm x) (g.1.symm w)) := by
  have hbase := g.1.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := x)
  have he := ((fullCoverTensorDeckValue p g).hasFDerivAt.comp x
    (hf.hasFDerivAt.comp x hbase)).fderiv
  exact congrArg (fun L => L w) he

run_cmd recordBoundary "ACTUAL_FULL_COVER_TENSOR_DECK_VALUE_AND_DERIVATIVE_END"

#print axioms full_cover_tensor_deck_value_norm
#print axioms full_cover_tensor_deck_transform_mul
#print axioms full_cover_tensor_deck_transform_fderiv



/-- Finite averaging over actual pairs of coordinate and fiber isometries. -/
def fullCoverTensorDeckAverage (p : ℕ)
    (Gamma : Subgroup ((Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))) [Fintype Gamma]
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) :=
  fun x => (Fintype.card Gamma : ℝ)⁻¹ •
    ∑ g : Gamma, fullCoverTensorDeckTransform p g.val f x

theorem full_cover_tensor_deck_average_invariant (p : ℕ)
    (Gamma : Subgroup ((Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))) [Fintype Gamma]
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (g : Gamma) :
    fullCoverTensorDeckTransform p g.val (fullCoverTensorDeckAverage p Gamma f) =
      fullCoverTensorDeckAverage p Gamma f := by
  funext x
  change fullCoverTensorDeckValue p g.val
      ((Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma,
        fullCoverTensorDeckTransform p h.val f (g.val.1.symm x)) =
    (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, fullCoverTensorDeckTransform p h.val f x
  rw [map_smul,map_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro h
  exact (congrFun (full_cover_tensor_deck_transform_mul p g.val h.val f) x).symm

theorem full_cover_tensor_deck_average_fixed_on (p : ℕ)
    (Gamma : Subgroup ((Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))) [Fintype Gamma]
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (U : Set (Model 4))
    (hf : ∀ g : Gamma, ∀ x ∈ U, fullCoverTensorDeckTransform p g.val f x = f x)
    (x : Model 4) (hx : x ∈ U) : fullCoverTensorDeckAverage p Gamma f x = f x := by
  have hc : (Fintype.card Gamma : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [fullCoverTensorDeckAverage,hf _ x hx,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hc,one_smul]

theorem full_cover_tensor_deck_average_smooth (p : ℕ)
    (Gamma : Subgroup ((Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))) [Fintype Gamma]
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fullCoverTensorDeckAverage p Gamma f) := by
  exact (ContDiff.sum (fun (g : Gamma) _ => full_cover_tensor_deck_transform_smooth p g.val f hf)).const_smul _

theorem full_cover_tensor_deck_transform_tsupport_subset (p : ℕ)
    (g : (Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) :
    tsupport (fullCoverTensorDeckTransform p g f) ⊆ g.1 '' tsupport f := by
  apply closure_minimal
  · intro x hx
    refine ⟨g.1.symm x,?_,g.1.apply_symm_apply x⟩
    by_contra hn
    have hz := image_eq_zero_of_notMem_tsupport hn
    exact hx (by simp only [fullCoverTensorDeckTransform,hz,map_zero])
  · exact g.1.toHomeomorph.isClosedMap _ (isClosed_tsupport f)

theorem full_cover_tensor_deck_average_tsupport_subset (p : ℕ)
    (Gamma : Subgroup ((Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))) [Fintype Gamma]
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) :
    tsupport (fullCoverTensorDeckAverage p Gamma f) ⊆ ⋃ g : Gamma, g.val.1 '' tsupport f := by
  have hc : IsClosed (⋃ g : Gamma, g.val.1 '' tsupport f) :=
    isClosed_iUnion_of_finite (fun g => g.val.1.toHomeomorph.isClosedMap _ (isClosed_tsupport f))
  apply closure_minimal ?_ hc
  intro x hx
  by_contra hn
  have he : ∀ g : Gamma, fullCoverTensorDeckTransform p g.val f x = 0 := by
    intro g
    apply image_eq_zero_of_notMem_tsupport
    intro hg
    exact hn (Set.mem_iUnion.mpr ⟨g,full_cover_tensor_deck_transform_tsupport_subset p g.val f hg⟩)
  apply hx
  change (Fintype.card Gamma : ℝ)⁻¹ • (∑ g : Gamma, fullCoverTensorDeckTransform p g.val f x) = 0
  rw [show (∑ g : Gamma, fullCoverTensorDeckTransform p g.val f x) = 0 by simp only [he,Finset.sum_const_zero]]
  exact smul_zero _

run_cmd recordBoundary "ACTUAL_FINITE_TENSOR_DECK_AVERAGE_INVARIANCE_SUPPORT_END"

#print axioms full_cover_tensor_deck_average_invariant
#print axioms full_cover_tensor_deck_average_tsupport_subset



theorem actual_original_tensor_lift_fixed_by_integer_deck
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (p : ℕ)
    (T : ASDAdjoint.CovariantTensor E p)
    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart E C p T) (k : ℤ)
    (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource G n C.chart) :
    fullCoverTensorDeckTransform p (actualOriginalJointDeckAction E C (Multiplicative.ofAdd k))
      (originalOrbifoldTensorLift E C p T hT) z = originalOrbifoldTensorLift E C p T hT z := by
  let R := actualNormalDeckRotation (ASDAdjoint.deckCircle n k)
  let y := R.symm z
  have hDy : ASDAdjoint.deckCoordinates n k y = z := by
    rw [← actual_normal_deck_rotation_original]
    exact R.apply_symm_apply z
  have hy : y ∈ ASDGeometry.uniformizingSource G n C.chart := by
    rw [← actual_original_deck_source_preimage E C k]
    change ASDAdjoint.deckCoordinates n k y ∈ ASDGeometry.uniformizingSource G n C.chart
    rwa [hDy]
  apply ContinuousMultilinearMap.ext
  intro v
  change C.isotropy k (originalOrbifoldTensorLift E C p T hT y (fun j => R.symm (v j))) =
    originalOrbifoldTensorLift E C p T hT z v
  have he := original_orbifold_tensor_lift_deck E C p T hT k y hy (fun j => R.symm (v j))
  have hd := (actual_original_deck_coordinates_hasFDerivAt n k y).fderiv
  rw [hd] at he
  change originalOrbifoldTensorLift E C p T hT (ASDAdjoint.deckCoordinates n k y)
      (fun j => R (R.symm (v j))) = _ at he
  simpa only [hDy,R.apply_symm_apply] using he.symm

theorem actual_original_tensor_lift_fixed_by_finite_deck
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (p : ℕ)
    (T : ASDAdjoint.CovariantTensor E p)
    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart E C p T)
    (g : actualOriginalFiniteDeckGroup E C)
    (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource G n C.chart) :
    fullCoverTensorDeckTransform p g.val (originalOrbifoldTensorLift E C p T hT) z =
      originalOrbifoldTensorLift E C p T hT z := by
  obtain ⟨k,hk⟩ := actual_original_finite_deck_has_integer_representative E C g
  rw [← hk]
  exact actual_original_tensor_lift_fixed_by_integer_deck E C p T hT k z hz

run_cmd recordBoundary "ACTUAL_ORIGINAL_TENSOR_LIFT_FIXED_BY_SAME_DECK_GROUP_END"

#print axioms actual_original_tensor_lift_fixed_by_integer_deck
#print axioms actual_original_tensor_lift_fixed_by_finite_deck



theorem actual_original_finite_deck_source_preimage
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (g : actualOriginalFiniteDeckGroup E C) :
    (g.val.1 : Model 4 → Model 4) ⁻¹' ASDGeometry.uniformizingSource G n C.chart =
      ASDGeometry.uniformizingSource G n C.chart := by
  obtain ⟨k,hk⟩ := actual_original_finite_deck_has_integer_representative E C g
  rw [← hk]
  change (actualNormalDeckRotation (ASDAdjoint.deckCircle n k) : Model 4 → Model 4) ⁻¹' _ = _
  have he : (actualNormalDeckRotation (ASDAdjoint.deckCircle n k) : Model 4 → Model 4) =
      ASDAdjoint.deckCoordinates n k := funext (actual_normal_deck_rotation_original n k)
  rw [he]
  exact actual_original_deck_source_preimage E C k

theorem actual_raw_finite_deck_same_cover_measurePreserving
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (g : actualOriginalFiniteDeckGroup S.bundle (S.atlas.charts s)) :
    let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
    let mu := ((volume : Measure (Model 4)).withDensity fun z => ENNReal.ofReal
      (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z)).restrict U
    MeasurePreserving (g.val.1 : Model 4 → Model 4) mu mu := by
  obtain ⟨k,hk⟩ := actual_original_finite_deck_has_integer_representative S.bundle (S.atlas.charts s) g
  rw [← hk]
  change MeasurePreserving (actualNormalDeckRotation (ASDAdjoint.deckCircle nu k) : Model 4 → Model 4) _ _
  have he : (actualNormalDeckRotation (ASDAdjoint.deckCircle nu k) : Model 4 → Model 4) =
      ASDAdjoint.deckCoordinates nu k := funext (actual_normal_deck_rotation_original nu k)
  rw [he]
  exact actual_raw_original_deck_cover_measurePreserving S hGeom s k

run_cmd recordBoundary "ACTUAL_FINITE_DECK_SAME_SOURCE_AND_PHYSICAL_MEASURE_END"

#print axioms actual_original_finite_deck_source_preimage
#print axioms actual_raw_finite_deck_same_cover_measurePreserving



theorem full_cover_tensor_deck_transform_memLp (p : ℕ)
    (g : (Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))
    (mu : Measure (Model 4))
    (hmp : MeasurePreserving (g.1.symm : Model 4 → Model 4) mu mu)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (hf : MemLp f 2 mu) : MemLp (fullCoverTensorDeckTransform p g f) 2 mu := by
  have hp := hf.comp_measurePreserving hmp
  have hm : AEStronglyMeasurable (fullCoverTensorDeckTransform p g f) mu :=
    (fullCoverTensorDeckValue p g).continuous.comp_aestronglyMeasurable hp.aestronglyMeasurable
  exact hp.congr_norm hm (Filter.Eventually.of_forall (fun x =>
    (full_cover_tensor_deck_value_norm p g (f (g.1.symm x))).symm))

theorem full_cover_tensor_deck_transform_L2_isometry (p : ℕ)
    (g : (Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))
    (mu : Measure (Model 4))
    (hmp : MeasurePreserving (g.1.symm : Model 4 → Model 4) mu mu)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (hf : MemLp f 2 mu) : eLpNorm (fullCoverTensorDeckTransform p g f) 2 mu = eLpNorm f 2 mu := by
  have hp := hf.comp_measurePreserving hmp
  have hm := (full_cover_tensor_deck_transform_memLp p g mu hmp f hf).aestronglyMeasurable
  exact (eLpNorm_congr_norm_ae hm hp.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => full_cover_tensor_deck_value_norm p g (f (g.1.symm x))))).trans
      (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp)

theorem full_cover_tensor_deck_transform_L2_convergence (p : ℕ)
    (g : (Model 4 ≃ₗᵢ[ℝ] Model 4) ×
      (F ≃ₗᵢ[ℝ] F))
    (mu : Measure (Model 4))
    (hmp : MeasurePreserving (g.1.symm : Model 4 → Model 4) mu mu)
    (f : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (b : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (hf : ∀ n, MemLp (f n) 2 mu) (hb : MemLp b 2 mu)
    (hv : Tendsto (fun n => eLpNorm (fun x => f n x - b x) 2 mu) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => fullCoverTensorDeckTransform p g (f n) x -
      fullCoverTensorDeckTransform p g b x) 2 mu) atTop (𝓝 0) := by
  have he (n : ℕ) : eLpNorm (fun x => fullCoverTensorDeckTransform p g (f n) x -
      fullCoverTensorDeckTransform p g b x) 2 mu = eLpNorm (fun x => f n x - b x) 2 mu := by
    have hh := full_cover_tensor_deck_transform_L2_isometry p g mu hmp
      (fun x => f n x - b x) ((hf n).sub hb)
    have hfun : fullCoverTensorDeckTransform p g (fun x => f n x - b x) =
        (fun x => fullCoverTensorDeckTransform p g (f n) x - fullCoverTensorDeckTransform p g b x) := by
      funext x
      change fullCoverTensorDeckValue p g (f n (g.1.symm x) - b (g.1.symm x)) =
        fullCoverTensorDeckValue p g (f n (g.1.symm x)) - fullCoverTensorDeckValue p g (b (g.1.symm x))
      exact map_sub _ _ _
    rw [hfun] at hh
    exact hh
  simpa only [he] using hv

run_cmd recordBoundary "ACTUAL_TENSOR_DECK_TRANSFORM_SAME_MEASURE_L2_ISOMETRY_END"

#print axioms full_cover_tensor_deck_transform_L2_isometry
#print axioms full_cover_tensor_deck_transform_L2_convergence



theorem full_cover_linear_map_basis_expansion
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Model 4 →L[ℝ] F) (w : Model 4) :
    L w = ∑ i : Fin 4, w i • L (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w]
  simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr]

theorem full_cover_fixed_direction_derivative_memLp
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure (Model 4)) (f : Model 4 → F) (w : Model 4)
    (hf : ∀ i : Fin 4, MemLp
      (fun x => fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) :
    MemLp (fun x => fderiv ℝ f x w) 2 mu := by
  have he : (fun x => fderiv ℝ f x w) =
      (fun x => ∑ i : Fin 4, w i • fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ i)) :=
    funext (fun x => full_cover_linear_map_basis_expansion (fderiv ℝ f x) w)
  rw [he]
  exact memLp_finsetSum Finset.univ (fun i _ => (hf i).const_smul (w i))

theorem full_cover_fixed_direction_derivative_L2_convergence
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure (Model 4)) (f : ℕ → Model 4 → F) (b : Model 4 → F) (w : Model 4)
    (hf : ∀ n i, MemLp (fun x => fderiv ℝ (f n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu)
    (hb : ∀ i, MemLp (fun x => fderiv ℝ b x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu)
    (hd : ∀ i : Fin 4, Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (f n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
        fderiv ℝ b x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (f n) x w - fderiv ℝ b x w) 2 mu) atTop (𝓝 0) := by
  let L := fun i : Fin 4 => (w i) • ContinuousLinearMap.id ℝ F
  have hs := full_cover_finite_clm_L2_tendsto_zero mu L
    (fun i n x => fderiv ℝ (f n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
      fderiv ℝ b x (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (fun i n => ((hf n i).aestronglyMeasurable.sub (hb i).aestronglyMeasurable)) hd
  have he (n : ℕ) : (fun x => fderiv ℝ (f n) x w - fderiv ℝ b x w) =
      (fun x => ∑ i : Fin 4, L i
        (fderiv ℝ (f n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
          fderiv ℝ b x (EuclideanSpace.basisFun (Fin 4) ℝ i))) := by
    funext x
    rw [full_cover_linear_map_basis_expansion (fderiv ℝ (f n) x) w,
      full_cover_linear_map_basis_expansion (fderiv ℝ b x) w]
    simp only [L,smul_apply,ContinuousLinearMap.id_apply,
      smul_sub,Finset.sum_sub_distrib]
  simpa only [← he] using hs

run_cmd recordBoundary "ACTUAL_COVER_H1_FIXED_DIRECTION_FROM_FOUR_AXES_END"

#print axioms full_cover_fixed_direction_derivative_L2_convergence



theorem actual_deck_circle_exhausts_roots (n : ℕ) (hn : 0 < n)
    (c : Circle) (hc : c ^ n = 1) : ∃ k : ℤ, ASDAdjoint.deckCircle n k = c := by
  obtain ⟨theta,rfl⟩ := Circle.exp_surjective c
  have he : Circle.exp ((n : ℝ) * theta) = 1 := by
    rwa [Circle.exp_natCast_mul]
  obtain ⟨k,hk⟩ := Circle.exp_eq_one.mp he
  refine ⟨k,?_⟩
  unfold ASDAdjoint.deckCircle
  congr 1
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  apply (div_eq_iff hnr).mpr
  nlinarith [hk]

run_cmd recordBoundary "ACTUAL_INTEGER_DECK_CIRCLES_EXHAUST_ACTUAL_ROOTS_END"
#print axioms actual_deck_circle_exhausts_roots



/-- The same deck action preserves the full ordinary first-jet approximation,
with rotated derivative directions derived from the four actual axes. -/
theorem full_cover_tensor_deck_transform_preserves_H1_approximation (p : ℕ)
    (g : (Model 4 ≃ₗᵢ[ℝ] Model 4) × (F ≃ₗᵢ[ℝ] F))
    (mu : Measure (Model 4))
    (hmp : MeasurePreserving (g.1.symm : Model 4 → Model 4) mu mu)
    (f : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (b : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (hfs : ∀ n, ContDiff ℝ ∞ (f n)) (hbs : ContDiff ℝ ∞ b)
    (hf : ∀ n, MemLp (f n) 2 mu) (hb : MemLp b 2 mu)
    (hdf : ∀ n i, MemLp (fun x => fderiv ℝ (f n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu)
    (hdb : ∀ i, MemLp (fun x => fderiv ℝ b x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu)
    (hv : Tendsto (fun n => eLpNorm (fun x => f n x - b x) 2 mu) atTop (𝓝 0))
    (hd : ∀ i : Fin 4, Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (f n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
        fderiv ℝ b x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) atTop (𝓝 0)) :
    let theta := fun n => fullCoverTensorDeckTransform p g (f n)
    let u := fullCoverTensorDeckTransform p g b
    (∀ n, ContDiff ℝ ∞ (theta n) ∧ MemLp (theta n) 2 mu ∧ ∀ i : Fin 4,
      MemLp (fun x => fderiv ℝ (theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
    MemLp u 2 mu ∧
    (∀ i : Fin 4, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
    Tendsto (fun n => eLpNorm (fun x => theta n x - u x) 2 mu) atTop (𝓝 0) ∧
    ∀ i : Fin 4, Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
        fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) atTop (𝓝 0) := by
  dsimp only
  have hDn (n : ℕ) (i : Fin 4) :
      (fun x => fderiv ℝ (fullCoverTensorDeckTransform p g (f n)) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
      fullCoverTensorDeckTransform p g
        (fun x => fderiv ℝ (f n) x (g.1.symm (EuclideanSpace.basisFun (Fin 4) ℝ i))) := by
    funext x
    exact full_cover_tensor_deck_transform_fderiv p g (f n) x _
      ((hfs n).differentiable (by simp) (g.1.symm x))
  have hDb (i : Fin 4) :
      (fun x => fderiv ℝ (fullCoverTensorDeckTransform p g b) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
      fullCoverTensorDeckTransform p g
        (fun x => fderiv ℝ b x (g.1.symm (EuclideanSpace.basisFun (Fin 4) ℝ i))) := by
    funext x
    exact full_cover_tensor_deck_transform_fderiv p g b x _
      (hbs.differentiable (by simp) (g.1.symm x))
  have hfn (n : ℕ) (i : Fin 4) := full_cover_fixed_direction_derivative_memLp mu (f n)
    (g.1.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)) (hdf n)
  have hbn (i : Fin 4) := full_cover_fixed_direction_derivative_memLp mu b
    (g.1.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)) hdb
  refine ⟨?_,full_cover_tensor_deck_transform_memLp p g mu hmp b hb,?_,
    full_cover_tensor_deck_transform_L2_convergence p g mu hmp f b hf hb hv,?_⟩
  · intro n
    refine ⟨full_cover_tensor_deck_transform_smooth p g (f n) (hfs n),
      full_cover_tensor_deck_transform_memLp p g mu hmp (f n) (hf n),?_⟩
    intro i
    rw [hDn]
    exact full_cover_tensor_deck_transform_memLp p g mu hmp _ (hfn n i)
  · intro i
    rw [hDb]
    exact full_cover_tensor_deck_transform_memLp p g mu hmp _ (hbn i)
  · intro i
    have he (n : ℕ) :
        (fun x => fderiv ℝ (fullCoverTensorDeckTransform p g (f n)) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
          fderiv ℝ (fullCoverTensorDeckTransform p g b) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
        (fun x => fullCoverTensorDeckTransform p g
          (fun z => fderiv ℝ (f n) z (g.1.symm (EuclideanSpace.basisFun (Fin 4) ℝ i))) x -
          fullCoverTensorDeckTransform p g
            (fun z => fderiv ℝ b z (g.1.symm (EuclideanSpace.basisFun (Fin 4) ℝ i))) x) := by
      exact congrArg₂ (fun a b : Model 4 → ContinuousMultilinearMap ℝ
        (fun _ : Fin p => Model 4) F => fun x => a x - b x) (hDn n i) (hDb i)
    have hh := full_cover_tensor_deck_transform_L2_convergence p g mu hmp
      (fun n x => fderiv ℝ (f n) x (g.1.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))
      (fun x => fderiv ℝ b x (g.1.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))
      (fun n => hfn n i) (hbn i)
      (full_cover_fixed_direction_derivative_L2_convergence mu f b
        (g.1.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)) hdf hdb hd)
    simpa only [← he] using hh

run_cmd recordBoundary "ACTUAL_TENSOR_DECK_TRANSFORM_FULL_H1_APPROXIMATION_END"
#print axioms full_cover_tensor_deck_transform_preserves_H1_approximation



/-- One bounded finite combination, used without changing any deck summand. -/
def fullCoverFiniteCombination
    {I : Type*} [Fintype I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : I → E →L[ℝ] G) : (I → E) →L[ℝ] G :=
  ∑ i : I, (L i).comp (ContinuousLinearMap.proj i)

theorem full_cover_finite_combination_apply
    {I : Type*} [Fintype I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : I → E →L[ℝ] G) (a : I → E) :
    fullCoverFiniteCombination L a = ∑ i : I, L i (a i) := by
  simp [fullCoverFiniteCombination]

theorem full_cover_finite_combination_smooth
    {I : Type*} [Fintype I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : I → E →L[ℝ] G) (a : I → Model 4 → E)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) :
    ContDiff ℝ ∞ (fun x => fullCoverFiniteCombination L (fun i => a i x)) := by
  exact (fullCoverFiniteCombination L).contDiff.comp (contDiff_pi.mpr ha)

theorem full_cover_finite_combination_fderiv
    {I : Type*} [Fintype I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : I → E →L[ℝ] G) (a : I → Model 4 → E) (x w : Model 4)
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) :
    fderiv ℝ (fun z => fullCoverFiniteCombination L (fun i => a i z)) x w =
      fullCoverFiniteCombination L (fun i => fderiv ℝ (a i) x w) := by
  have hp : HasFDerivAt (fun z => fun i => a i z)
      (ContinuousLinearMap.pi (fun i => fderiv ℝ (a i) x)) x :=
    hasFDerivAt_pi.mpr (fun i => (ha i).hasFDerivAt)
  have he := ((fullCoverFiniteCombination L).hasFDerivAt.comp x hp).fderiv
  have hv := congrArg (fun D => D w) he
  change fderiv ℝ (fun z => fullCoverFiniteCombination L (fun i => a i z)) x w =
    fullCoverFiniteCombination L (fun i => fderiv ℝ (a i) x w) at hv
  exact hv

run_cmd recordBoundary "ACTUAL_FINITE_BOUNDED_COMBINATION_SMOOTH_FIRST_JET_END"
#print axioms full_cover_finite_combination_fderiv



theorem full_cover_finite_combination_memLp
    {I : Type*} [Fintype I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : I → E →L[ℝ] G) (mu : Measure (Model 4)) (a : I → Model 4 → E)
    (ha : ∀ i, MemLp (a i) 2 mu) :
    MemLp (fun x => fullCoverFiniteCombination L (fun i => a i x)) 2 mu := by
  have hh := memLp_finsetSum Finset.univ (fun i _ => (L i).comp_memLp' (ha i))
  simpa only [full_cover_finite_combination_apply,Function.comp_def] using hh

theorem full_cover_finite_combination_L2_convergence
    {I : Type*} [Fintype I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : I → E →L[ℝ] G) (mu : Measure (Model 4))
    (a : I → ℕ → Model 4 → E) (b : I → Model 4 → E)
    (ha : ∀ i n, MemLp (a i n) 2 mu) (hb : ∀ i, MemLp (b i) 2 mu)
    (hv : ∀ i, Tendsto (fun n => eLpNorm (fun x => a i n x - b i x) 2 mu) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x =>
      fullCoverFiniteCombination L (fun i => a i n x) -
        fullCoverFiniteCombination L (fun i => b i x)) 2 mu) atTop (𝓝 0) := by
  have hs := full_cover_finite_clm_L2_tendsto_zero mu L
    (fun i n x => a i n x - b i x)
    (fun i n => (ha i n).aestronglyMeasurable.sub (hb i).aestronglyMeasurable) hv
  have he (n : ℕ) :
      (fun x => fullCoverFiniteCombination L (fun i => a i n x) -
        fullCoverFiniteCombination L (fun i => b i x)) =
      (fun x => ∑ i : I, L i (a i n x - b i x)) := by
    funext x
    rw [← map_sub,full_cover_finite_combination_apply]
    rfl
  simpa only [← he] using hs

theorem full_cover_finite_combination_preserves_H1_approximation
    {I : Type*} [Fintype I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : I → E →L[ℝ] G) (mu : Measure (Model 4))
    (a : I → ℕ → Model 4 → E) (b : I → Model 4 → E)
    (has : ∀ i n, ContDiff ℝ ∞ (a i n)) (hbs : ∀ i, ContDiff ℝ ∞ (b i))
    (ha : ∀ i n, MemLp (a i n) 2 mu) (hb : ∀ i, MemLp (b i) 2 mu)
    (hda : ∀ i n j, MemLp
      (fun x => fderiv ℝ (a i n) x (EuclideanSpace.basisFun (Fin 4) ℝ j)) 2 mu)
    (hdb : ∀ i j, MemLp
      (fun x => fderiv ℝ (b i) x (EuclideanSpace.basisFun (Fin 4) ℝ j)) 2 mu)
    (hv : ∀ i, Tendsto (fun n => eLpNorm (fun x => a i n x - b i x) 2 mu) atTop (𝓝 0))
    (hd : ∀ i j, Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (a i n) x (EuclideanSpace.basisFun (Fin 4) ℝ j) -
        fderiv ℝ (b i) x (EuclideanSpace.basisFun (Fin 4) ℝ j)) 2 mu) atTop (𝓝 0)) :
    let theta := fun n x => fullCoverFiniteCombination L (fun i => a i n x)
    let u := fun x => fullCoverFiniteCombination L (fun i => b i x)
    (∀ n, ContDiff ℝ ∞ (theta n) ∧ MemLp (theta n) 2 mu ∧ ∀ j : Fin 4,
      MemLp (fun x => fderiv ℝ (theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ j)) 2 mu) ∧
    MemLp u 2 mu ∧
    (∀ j : Fin 4, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ j)) 2 mu) ∧
    Tendsto (fun n => eLpNorm (fun x => theta n x - u x) 2 mu) atTop (𝓝 0) ∧
    ∀ j : Fin 4, Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ j) -
        fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ j)) 2 mu) atTop (𝓝 0) := by
  dsimp only
  have hDa (n : ℕ) (x : Model 4) (j : Fin 4) :
      fderiv ℝ (fun z => fullCoverFiniteCombination L (fun i => a i n z)) x
        (EuclideanSpace.basisFun (Fin 4) ℝ j) =
      fullCoverFiniteCombination L (fun i => fderiv ℝ (a i n) x (EuclideanSpace.basisFun (Fin 4) ℝ j)) :=
    full_cover_finite_combination_fderiv L (fun i => a i n) x _
      (fun i => (has i n).differentiable (by simp) x)
  have hDb (x : Model 4) (j : Fin 4) :
      fderiv ℝ (fun z => fullCoverFiniteCombination L (fun i => b i z)) x
        (EuclideanSpace.basisFun (Fin 4) ℝ j) =
      fullCoverFiniteCombination L (fun i => fderiv ℝ (b i) x (EuclideanSpace.basisFun (Fin 4) ℝ j)) :=
    full_cover_finite_combination_fderiv L b x _ (fun i => (hbs i).differentiable (by simp) x)
  refine ⟨?_,full_cover_finite_combination_memLp L mu b hb,?_,
    full_cover_finite_combination_L2_convergence L mu a b ha hb hv,?_⟩
  · intro n
    refine ⟨full_cover_finite_combination_smooth L (fun i => a i n) (fun i => has i n),
      full_cover_finite_combination_memLp L mu (fun i => a i n) (fun i => ha i n),?_⟩
    intro j
    simpa only [hDa] using full_cover_finite_combination_memLp L mu
      (fun i x => fderiv ℝ (a i n) x (EuclideanSpace.basisFun (Fin 4) ℝ j)) (fun i => hda i n j)
  · intro j
    simpa only [hDb] using full_cover_finite_combination_memLp L mu
      (fun i x => fderiv ℝ (b i) x (EuclideanSpace.basisFun (Fin 4) ℝ j)) (fun i => hdb i j)
  · intro j
    simpa only [hDa,hDb] using full_cover_finite_combination_L2_convergence L mu
      (fun i n x => fderiv ℝ (a i n) x (EuclideanSpace.basisFun (Fin 4) ℝ j))
      (fun i x => fderiv ℝ (b i) x (EuclideanSpace.basisFun (Fin 4) ℝ j))
      (fun i n => hda i n j) (fun i => hdb i j) (fun i => hd i j)

run_cmd recordBoundary "ACTUAL_FINITE_BOUNDED_COMBINATION_H1_APPROXIMATION_END"
#print axioms full_cover_finite_combination_preserves_H1_approximation



/-- Finite averaging preserves the actual first-jet approximation in the
same measure; every summand is the literal coordinate/fiber deck action. -/
theorem full_cover_tensor_deck_average_preserves_H1_approximation (p : ℕ)
    (Gamma : Subgroup ((Model 4 ≃ₗᵢ[ℝ] Model 4) × (F ≃ₗᵢ[ℝ] F))) [Fintype Gamma]
    (mu : Measure (Model 4))
    (hmp : ∀ g : Gamma, MeasurePreserving (g.val.1.symm : Model 4 → Model 4) mu mu)
    (f : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (b : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (hfs : ∀ n, ContDiff ℝ ∞ (f n)) (hbs : ContDiff ℝ ∞ b)
    (hf : ∀ n, MemLp (f n) 2 mu) (hb : MemLp b 2 mu)
    (hdf : ∀ n i, MemLp (fun x => fderiv ℝ (f n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu)
    (hdb : ∀ i, MemLp (fun x => fderiv ℝ b x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu)
    (hv : Tendsto (fun n => eLpNorm (fun x => f n x - b x) 2 mu) atTop (𝓝 0))
    (hd : ∀ i : Fin 4, Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (f n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
        fderiv ℝ b x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) atTop (𝓝 0)) :
    let theta := fun n => fullCoverTensorDeckAverage p Gamma (f n)
    let u := fullCoverTensorDeckAverage p Gamma b
    (∀ n, ContDiff ℝ ∞ (theta n) ∧ MemLp (theta n) 2 mu ∧ ∀ i : Fin 4,
      MemLp (fun x => fderiv ℝ (theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
    MemLp u 2 mu ∧
    (∀ i : Fin 4, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
    Tendsto (fun n => eLpNorm (fun x => theta n x - u x) 2 mu) atTop (𝓝 0) ∧
    ∀ i : Fin 4, Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
        fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) atTop (𝓝 0) := by
  let L := fun _ : Gamma => (Fintype.card Gamma : ℝ)⁻¹ •
    ContinuousLinearMap.id ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
  have ht (g : Gamma) := full_cover_tensor_deck_transform_preserves_H1_approximation
    p g.val mu (hmp g) f b hfs hbs hf hb hdf hdb hv hd
  have hm (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) :
      (fun x => fullCoverFiniteCombination L
        (fun g : Gamma => fullCoverTensorDeckTransform p g.val a x)) =
      fullCoverTensorDeckAverage p Gamma a := by
    funext x
    simp [full_cover_finite_combination_apply,L,fullCoverTensorDeckAverage,Finset.smul_sum]
  have hs := full_cover_finite_combination_preserves_H1_approximation L mu
    (fun (g : Gamma) n => fullCoverTensorDeckTransform p g.val (f n))
    (fun g : Gamma => fullCoverTensorDeckTransform p g.val b)
    (fun g n => ((ht g).1 n).1) (fun g => full_cover_tensor_deck_transform_smooth p g.val b hbs)
    (fun g n => ((ht g).1 n).2.1) (fun g => (ht g).2.1)
    (fun g n i => ((ht g).1 n).2.2 i) (fun g i => (ht g).2.2.1 i)
    (fun g => (ht g).2.2.2.1) (fun g i => (ht g).2.2.2.2 i)
  have hma (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) (x : Model 4) :
      fullCoverFiniteCombination L (fun g : Gamma => fullCoverTensorDeckTransform p g.val a x) =
        fullCoverTensorDeckAverage p Gamma a x := congrFun (hm a) x
  simpa only [hm,hma] using hs

run_cmd recordBoundary "ACTUAL_FINITE_TENSOR_DECK_AVERAGE_SAME_MEASURE_H1_END"
#print axioms full_cover_tensor_deck_average_preserves_H1_approximation



/-- The scalar cutoff induced by exactly the same finite deck average. -/
def fullCoverScalarDeckAverage
    (Gamma : Subgroup ((Model 4 ≃ₗᵢ[ℝ] Model 4) × (F ≃ₗᵢ[ℝ] F))) [Fintype Gamma]
    (chi : Model 4 → ℝ) :=
  fun x => (Fintype.card Gamma : ℝ)⁻¹ * ∑ g : Gamma, chi (g.val.1.symm x)

theorem full_cover_scalar_deck_average_smooth
    (Gamma : Subgroup ((Model 4 ≃ₗᵢ[ℝ] Model 4) × (F ≃ₗᵢ[ℝ] F))) [Fintype Gamma]
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) :
    ContDiff ℝ ∞ (fullCoverScalarDeckAverage Gamma chi) := by
  exact contDiff_const.mul (ContDiff.sum (fun (g : Gamma) _ =>
    hchi.comp g.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff))

theorem full_cover_deck_average_cutoff_fixed_tensor (p : ℕ)
    (Gamma : Subgroup ((Model 4 ≃ₗᵢ[ℝ] Model 4) × (F ≃ₗᵢ[ℝ] F))) [Fintype Gamma]
    (chi : Model 4 → ℝ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (U : Set (Model 4))
    (hf : ∀ g : Gamma, ∀ x ∈ U, fullCoverTensorDeckTransform p g.val f x = f x)
    (x : Model 4) (hx : x ∈ U) :
    fullCoverTensorDeckAverage p Gamma (fun z => chi z • f z) x =
      fullCoverScalarDeckAverage Gamma chi x • f x := by
  have he (g : Gamma) : fullCoverTensorDeckTransform p g.val (fun z => chi z • f z) x =
      chi (g.val.1.symm x) • f x := by
    change fullCoverTensorDeckValue p g.val (chi (g.val.1.symm x) • f (g.val.1.symm x)) = _
    rw [map_smul]
    exact congrArg (fun T => chi (g.val.1.symm x) • T) (hf g x hx)
  simp only [fullCoverTensorDeckAverage,fullCoverScalarDeckAverage,he,← Finset.sum_smul,smul_smul]

run_cmd recordBoundary "ACTUAL_DECK_AVERAGE_ORIGINAL_CUTOFF_TENSOR_FORMULA_END"
#print axioms full_cover_deck_average_cutoff_fixed_tensor


open KnotHolonomy.Dots.Development.SingularAnalysis


theorem actual_normal_uniformizing_fibers_are_integer_deck (n : ℕ) (hn : 0 < n)
    (z w : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0)
    (he : ASDGeometry.normalUniformizingCoordinates n w = ASDGeometry.normalUniformizingCoordinates n z) :
    ∃ k : ℤ, w = ASDAdjoint.deckCoordinates n k z := by
  have ht : actualTangentialCoordinateProjection w = actualTangentialCoordinateProjection z := by
    simpa only [actual_normal_uniformizing_coordinates_tangential] using
      congrArg actualTangentialCoordinateProjection he
  have hnormal : NormalCone.coverMap n (ASDGeometry.normalProjection w) =
      NormalCone.coverMap n (ASDGeometry.normalProjection z) := by
    simpa only [actual_normal_uniformizing_coordinates_normal] using congrArg ASDGeometry.normalProjection he
  obtain ⟨c,hc,hw⟩ := (CompatibleCover.coverMap_fiber_iff n hz (ASDGeometry.normalProjection w)).mp hnormal
  obtain ⟨k,hk⟩ := actual_deck_circle_exhausts_roots n hn c hc
  refine ⟨k,?_⟩
  rw [← actual_normal_deck_rotation_original]
  apply actualFullRealCoverSplit.injective
  rw [actual_full_real_cover_split_apply,actual_full_real_cover_split_apply]
  apply congrArg (WithLp.toLp 2)
  have hp := actual_normal_deck_rotation_projections (ASDAdjoint.deckCircle n k) z
  apply Prod.ext
  · exact ht.trans hp.1.symm
  · rw [← hk] at hw
    exact hw.trans hp.2.symm

run_cmd recordBoundary "ACTUAL_UNIFORMIZING_FIBERS_ARE_ORIGINAL_INTEGER_DECK_END"
#print axioms actual_normal_uniformizing_fibers_are_integer_deck


theorem actual_original_cover_point_fibers_are_integer_deck
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega)
    (z w : ASDAdjoint.OffAxisSource (G := G) n C.chart)
    (he : ASDAdjoint.coverPoint n C.chart w = ASDAdjoint.coverPoint n C.chart z) :
    ∃ k : ℤ, w.val = ASDAdjoint.deckCoordinates n k z.val := by
  have hz : ASDGeometry.normalProjection z.val ≠ 0 := by
    have hp := (Set.ext_iff.mp (actual_off_axis_source_eq n C.chart) z.val).mp z.property
    exact hp.2
  have hbase := congrArg (fun q : ASDGeometry.Complement G => q.val) he
  change C.chart.chart (ASDGeometry.normalUniformizingCoordinates n w.val) =
    C.chart.chart (ASDGeometry.normalUniformizingCoordinates n z.val) at hbase
  have hcoords := C.chart.chart.injOn w.property.1 z.property.1 hbase
  exact actual_normal_uniformizing_fibers_are_integer_deck n C.positive_order z.val w.val hz hcoords

run_cmd recordBoundary "ACTUAL_ORIGINAL_PHYSICAL_COVER_POINT_FIBERS_DECK_END"
#print axioms actual_original_cover_point_fibers_are_integer_deck



theorem full_cover_scalar_deck_average_invariant
    (Gamma : Subgroup ((Model 4 ≃ₗᵢ[ℝ] Model 4) × (F ≃ₗᵢ[ℝ] F))) [Fintype Gamma]
    (chi : Model 4 → ℝ) (g : Gamma) (x : Model 4) :
    fullCoverScalarDeckAverage Gamma chi (g.val.1.symm x) = fullCoverScalarDeckAverage Gamma chi x := by
  unfold fullCoverScalarDeckAverage
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro h
  rfl

theorem full_cover_tensor_deck_average_compact_support (p : ℕ)
    (Gamma : Subgroup ((Model 4 ≃ₗᵢ[ℝ] Model 4) × (F ≃ₗᵢ[ℝ] F))) [Fintype Gamma]
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (K : Set (Model 4)) (hK : IsCompact K) (hf : tsupport f ⊆ K) :
    HasCompactSupport (fullCoverTensorDeckAverage p Gamma f) ∧
      tsupport (fullCoverTensorDeckAverage p Gamma f) ⊆ ⋃ g : Gamma, g.val.1 '' K := by
  have hs : tsupport (fullCoverTensorDeckAverage p Gamma f) ⊆ ⋃ g : Gamma, g.val.1 '' K :=
    (full_cover_tensor_deck_average_tsupport_subset p Gamma f).trans
      (iUnion_mono (fun g => Set.image_mono hf))
  have hc : IsCompact (⋃ g : Gamma, g.val.1 '' K) :=
    isCompact_iUnion (fun g => hK.image g.val.1.continuous)
  exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs,hs⟩

theorem actual_original_finite_deck_normal_zero_iff
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (g : actualOriginalFiniteDeckGroup E C) (z : Model 4) :
    ASDGeometry.normalProjection (g.val.1 z) = 0 ↔ ASDGeometry.normalProjection z = 0 := by
  obtain ⟨k,hk⟩ := actual_original_finite_deck_has_integer_representative E C g
  rw [← hk]
  change ASDGeometry.normalProjection (actualNormalDeckRotation (ASDAdjoint.deckCircle n k) z) = 0 ↔ _
  rw [(actual_normal_deck_rotation_projections (ASDAdjoint.deckCircle n k) z).2]
  constructor
  · intro he
    apply (CompatibleCover.normalRotation (ASDAdjoint.deckCircle n k)).injective
    simpa only [map_zero] using he
  · intro he
    rw [he,map_zero]

run_cmd recordBoundary "ACTUAL_DECK_AVERAGE_COMPACT_SUPPORT_AND_DELETED_AXIS_END"
#print axioms full_cover_scalar_deck_average_invariant
#print axioms full_cover_tensor_deck_average_compact_support
#print axioms actual_original_finite_deck_normal_zero_iff



theorem full_cover_tensor_deck_average_covariance (p : ℕ)
    (Gamma : Subgroup ((Model 4 ≃ₗᵢ[ℝ] Model 4) × (F ≃ₗᵢ[ℝ] F))) [Fintype Gamma]
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (g : Gamma) (z : Model 4) (v : Fin p → Model 4) :
    fullCoverTensorDeckAverage p Gamma f (g.val.1 z) (fun j => g.val.1 (v j)) =
      g.val.2 (fullCoverTensorDeckAverage p Gamma f z v) := by
  have he := congrFun (full_cover_tensor_deck_average_invariant p Gamma f g) (g.val.1 z)
  have hv := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F =>
    T (fun j => g.val.1 (v j))) he
  change g.val.2 (fullCoverTensorDeckAverage p Gamma f (g.val.1.symm (g.val.1 z))
      (fun j => g.val.1.symm (g.val.1 (v j)))) =
    fullCoverTensorDeckAverage p Gamma f (g.val.1 z) (fun j => g.val.1 (v j)) at hv
  simpa only [g.val.1.symm_apply_apply] using hv.symm

theorem actual_original_deck_average_integer_covariance
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) [Fintype (actualOriginalFiniteDeckGroup E C)]
    (p : ℕ) (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (k : ℤ) (z : Model 4) (v : Fin p → Model 4) :
    fullCoverTensorDeckAverage p (actualOriginalFiniteDeckGroup E C) f (ASDAdjoint.deckCoordinates n k z)
      (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates n k) z (v j)) =
    C.isotropy k (fullCoverTensorDeckAverage p (actualOriginalFiniteDeckGroup E C) f z v) := by
  let g : actualOriginalFiniteDeckGroup E C :=
    ⟨actualOriginalJointDeckAction E C (Multiplicative.ofAdd k),actual_original_integer_deck_in_finite_group E C k⟩
  have he := full_cover_tensor_deck_average_covariance p (actualOriginalFiniteDeckGroup E C) f g z v
  change fullCoverTensorDeckAverage p (actualOriginalFiniteDeckGroup E C) f
      (actualNormalDeckRotation (ASDAdjoint.deckCircle n k) z)
      (fun j => actualNormalDeckRotation (ASDAdjoint.deckCircle n k) (v j)) =
    C.isotropy k (fullCoverTensorDeckAverage p (actualOriginalFiniteDeckGroup E C) f z v) at he
  rw [(actual_original_deck_coordinates_hasFDerivAt n k z).fderiv]
  change fullCoverTensorDeckAverage p (actualOriginalFiniteDeckGroup E C) f (ASDAdjoint.deckCoordinates n k z)
      (fun j => actualNormalDeckRotation (ASDAdjoint.deckCircle n k) (v j)) = _
  rwa [actual_normal_deck_rotation_original] at he

theorem actual_original_deck_invariant_scalar_on_finite_group
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega)
    (chi : Model 4 → ℝ) (hchi : ∀ k : ℤ, ∀ z, chi (ASDAdjoint.deckCoordinates n k z) = chi z)
    (g : actualOriginalFiniteDeckGroup E C) (z : Model 4) : chi (g.val.1.symm z) = chi z := by
  obtain ⟨k,hk⟩ := actual_original_finite_deck_has_integer_representative E C g⁻¹
  change chi ((g⁻¹).val.1 z) = chi z
  rw [← hk]
  change chi (actualNormalDeckRotation (ASDAdjoint.deckCircle n k) z) = chi z
  simpa only [actual_normal_deck_rotation_original] using hchi k z

theorem actual_original_localized_tensor_fixed_by_finite_deck
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart E C p T)
    (chi : Model 4 → ℝ) (hchiU : tsupport chi ⊆ ASDGeometry.uniformizingSource G n C.chart)
    (hchideck : ∀ k : ℤ, ∀ z, chi (ASDAdjoint.deckCoordinates n k z) = chi z)
    (g : actualOriginalFiniteDeckGroup E C) (x : Model 4) :
    fullCoverTensorDeckTransform p g.val (fun z => chi z • originalOrbifoldTensorLift E C p T hT z) x =
      chi x • originalOrbifoldTensorLift E C p T hT x := by
  change fullCoverTensorDeckValue p g.val
      (chi (g.val.1.symm x) • originalOrbifoldTensorLift E C p T hT (g.val.1.symm x)) = _
  rw [map_smul,actual_original_deck_invariant_scalar_on_finite_group E C chi hchideck g x]
  by_cases hx : x ∈ ASDGeometry.uniformizingSource G n C.chart
  · exact congrArg (fun W => chi x • W) (actual_original_tensor_lift_fixed_by_finite_deck E C p T hT g x hx)
  · have hzero : chi x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hchiU h))
    rw [hzero]
    apply ContinuousMultilinearMap.ext
    intro v
    change (0 : ℝ) • (fullCoverTensorDeckValue p g.val
        (originalOrbifoldTensorLift E C p T hT (g.val.1.symm x)) v) =
      (0 : ℝ) • (originalOrbifoldTensorLift E C p T hT x v)
    exact (zero_smul ℝ _).trans (zero_smul ℝ _).symm

run_cmd recordBoundary "ACTUAL_ORIGINAL_INTEGER_DECK_COVARIANCE_AND_CUTOFF_FIXED_END"
#print axioms actual_original_deck_average_integer_covariance
#print axioms actual_original_localized_tensor_fixed_by_finite_deck



/-- Actual original core approximation with the ORIGINAL integer deck law.
The cutoff hypothesis is only ordinary smoothness, compact support in the
original chart, and invariance under its original explicit deck rotations. -/
theorem actual_original_core_invariant_cutoff_has_equivariant_axis_deleted_approximants
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchic : HasCompactSupport chi)
    (hchiU : tsupport chi ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hchideck : ∀ j : ℤ, ∀ z, chi (ASDAdjoint.deckCoordinates nu j z) = chi z) :
    let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
    let mu := ((volume : Measure (Model 4)).withDensity fun z => ENNReal.ofReal
      (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z)).restrict U
    let u := fun z => chi z • originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s) z
    ∃ (L : Set (Model 4))
      (Theta : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel),
      IsCompact L ∧ tsupport chi ⊆ L ∧ L ⊆ U ∧
      mu {z | ASDGeometry.normalProjection z = 0} = 0 ∧ MemLp u 2 mu ∧
      (∀ i : Fin 4, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
      (∀ n, ContDiff ℝ ∞ (Theta n) ∧ HasCompactSupport (Theta n) ∧
        tsupport (Theta n) ⊆ L ∧ tsupport (Theta n) ⊆ U \ {z | ASDGeometry.normalProjection z = 0} ∧
        MemLp (Theta n) 2 mu ∧
        (∀ i : Fin 4, MemLp (fun x => fderiv ℝ (Theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
        ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
          Theta n (ASDAdjoint.deckCoordinates nu j z)
            (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
          (S.atlas.charts s).isotropy j (Theta n z v)) ∧
      Tendsto (fun n => eLpNorm (fun x => Theta n x - u x) 2 mu) atTop (𝓝 0) ∧
      ∀ i : Fin 4, Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (Theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
          fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) atTop (𝓝 0) := by
  let C := S.atlas.charts s
  let Gamma := actualOriginalFiniteDeckGroup S.bundle C
  let _ : Finite Gamma := actual_original_joint_deck_group_finite S.bundle C
  let _ : Fintype Gamma := Fintype.ofFinite Gamma
  let U := ASDGeometry.uniformizingSource S.completion nu C.chart
  let mu := ((volume : Measure (Model 4)).withDensity fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z)).restrict U
  let F0 := originalOrbifoldTensorLift S.bundle C p a.val.val (a.property s)
  let u := fun z => chi z • F0 z
  obtain ⟨L,theta,hL,hKL,hLU,haxis,hu,hdu,htheta,hv,hd⟩ :=
    actual_original_core_local_tensor_has_axis_deleted_approximants S hGeom s p k a chi hchi hchic hchiU
  have hmp (g : Gamma) : MeasurePreserving (g.val.1.symm : Model 4 → Model 4) mu mu := by
    have he := actual_raw_finite_deck_same_cover_measurePreserving S hGeom s g⁻¹
    change MeasurePreserving (g.val.1.symm : Model 4 → Model 4) mu mu at he
    exact he
  have hus : ContDiff ℝ ∞ u :=
    (full_cover_smooth_cutoff_local_coefficient U
      (ASDGeometry.uniformizingSource_isOpen S.completion nu C.chart) F0
      (original_orbifold_tensor_lift_smooth S.bundle C p a.val.val (a.property s))
      chi hchi hchic hchiU).1
  have hfixed : fullCoverTensorDeckAverage p Gamma u = u := by
    funext x
    exact full_cover_tensor_deck_average_fixed_on p Gamma u Set.univ
      (fun g y _ => actual_original_localized_tensor_fixed_by_finite_deck S.bundle C p a.val.val
        (a.property s) chi hchiU hchideck g y) x (Set.mem_univ x)
  obtain ⟨hA,huA,hduA,hvA,hdA⟩ := full_cover_tensor_deck_average_preserves_H1_approximation p Gamma mu
    hmp theta u (fun n => (htheta n).1) hus
    (fun n => (htheta n).2.2.2.2.1) hu (fun n i => (htheta n).2.2.2.2.2 i) hdu hv hd
  rw [hfixed] at huA hduA hvA hdA
  let Lg := ⋃ g : Gamma, g.val.1 '' L
  let Theta := fun n => fullCoverTensorDeckAverage p Gamma (theta n)
  have hLg : IsCompact Lg := isCompact_iUnion (fun g => hL.image g.val.1.continuous)
  have hKU (g : Gamma) (y : Model 4) (hy : y ∈ U) : g.val.1 y ∈ U := by
    have hp := actual_original_finite_deck_source_preimage S.bundle C g
    change y ∈ (g.val.1 : Model 4 → Model 4) ⁻¹' ASDGeometry.uniformizingSource S.completion nu C.chart
    rw [hp]
    exact hy
  have hKLg : tsupport chi ⊆ Lg := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨1,⟨x,hKL hx,rfl⟩⟩
  have hLgU : Lg ⊆ U := by
    intro x hx
    obtain ⟨g,hgx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y,hy,rfl⟩ := hgx
    exact hKU g y (hLU hy)
  have hcomp (n : ℕ) := full_cover_tensor_deck_average_compact_support p Gamma (theta n) L hL
    ((htheta n).2.2.1)
  have hdel (n : ℕ) : tsupport (Theta n) ⊆ U \ {z | ASDGeometry.normalProjection z = 0} := by
    intro x hx
    obtain ⟨g,hgx⟩ := Set.mem_iUnion.mp ((full_cover_tensor_deck_average_tsupport_subset p Gamma (theta n)) hx)
    obtain ⟨y,hy,rfl⟩ := hgx
    have hydel := (htheta n).2.2.2.1 hy
    refine ⟨hKU g y hydel.1,?_⟩
    intro hz
    exact hydel.2 ((actual_original_finite_deck_normal_zero_iff S.bundle C g y).mp hz)
  refine ⟨Lg,Theta,hLg,hKLg,hLgU,haxis,hu,hdu,?_,hvA,hdA⟩
  intro n
  refine ⟨(hA n).1,(hcomp n).1,(hcomp n).2,hdel n,(hA n).2.1,(hA n).2.2,?_⟩
  intro j z v
  exact actual_original_deck_average_integer_covariance S.bundle C p (theta n) j z v

run_cmd recordBoundary "ACTUAL_ORIGINAL_CORE_EQUIVARIANT_AXIS_DELETED_H1_APPROXIMATION_END"
#print axioms actual_original_core_invariant_cutoff_has_equivariant_axis_deleted_approximants

end ActualDeckTensorAction




end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
