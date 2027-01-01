import P023LocalIntegrationNaturality
import SC01ActualLocalForms
import SC22DeckGeometry

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter Convexity CategoryTheory MeasureTheory
open scoped ContDiff Manifold Topology Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC01 GC01 SC22R1

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (O : TopologicalSpace.Opens (SC01.Filled x d n))

def localFace : Set O := {y | y.val ∈ actualBoundary x d n hn}

/-- On an open part of the simplex interior, a boundary-valued actual
simplex factors smoothly through the original boundary inclusion. -/
theorem relative_local_coefficient_zero (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (O))).obj (Opposite.op ⦋m⦌))
    (a : DR01.localRelative x d n hn O k)
    (hB : ∀ w : StdSimplex ℝ (Fin (m+1)),
      (TopCat.toSSetObjEquiv (TopCat.of (O)) (Opposite.op ⦋m⦌) s) w ∈
        localFace x d n hn O)
    (p : O) (U : Set (IF01.Coordinates m)) (hU : IsOpen U)
    (f : IF01.Coordinates m → E4) (hf : ContDiffOn ℝ ∞ f U)
    (hsrc : letI := capFilledChartedSpace x d n hn
      ∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U →
        (TopCat.toSSetObjEquiv (TopCat.of (O)) (Opposite.op ⦋m⦌) s)
          (affineSimplexPoint m y hy) ∈ (extChartAt (𝓡∂4) p).source)
    (hread : letI := capFilledChartedSpace x d n hn
      ∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U →
        f y = extChartAt (𝓡∂4) p
          ((TopCat.toSSetObjEquiv (TopCat.of (O)) (Opposite.op ⦋m⦌) s)
            (affineSimplexPoint m y hy)))
    (z : IF01.Coordinates m) (hz : z ∈ interior (IF01.coordinateSimplex m))
    (hzU : z ∈ U) :
    letI := capFilledChartedSpace x d n hn
    (nativeCoordinate (𝓡∂4) k a.val.val p (f z)).compContinuousLinearMap
      (fderiv ℝ f z) = 0 := by
  classical
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  let J := 𝓘(ℝ,IF01.Coordinates m)
  let K := 𝓘(ℝ,E4)
  let I := 𝓡∂4
  let S := interior (IF01.coordinateSimplex m) ∩ U
  have hS : IsOpen S := isOpen_interior.inter hU
  have hzS : z ∈ S := ⟨hz,hzU⟩
  let e := extChartAt I p
  let F := fun y => e.symm (f y)
  have hmap : MapsTo f S e.target := by
    intro y hy
    rw [hread y (interior_subset hy.1) hy.2]
    exact e.map_source (hsrc y (interior_subset hy.1) hy.2)
  have hFb : ∀ y ∈ S, F y ∈ localFace x d n hn O := by
    intro y hy
    dsimp [F]
    rw [hread y (interior_subset hy.1) hy.2,
      e.left_inv (hsrc y (interior_subset hy.1) hy.2)]
    exact hB (affineSimplexPoint m y (interior_subset hy.1))
  let b0 : DR01.actualOpenBoundary x d n hn O := ⟨⟨(F z).val,hFb z hzS⟩,(F z).property⟩
  let g : IF01.Coordinates m → DR01.actualOpenBoundary x d n hn O :=
    fun y => if hy : y ∈ S then ⟨⟨(F y).val,hFb y hy⟩,(F y).property⟩ else b0
  have hval : ∀ y ∈ S, DR01.localBoundaryInclusion x d n hn O (g y) = F y := by
    intro y hy
    simp only [g, dif_pos hy]
    rfl
  have hvalev : (fun y => DR01.localBoundaryInclusion x d n hn O (g y)) =ᶠ[𝓝 z] F := by
    filter_upwards [hS.mem_nhds hzS] with y hy
    exact hval y hy
  have hfS : ContMDiffOn J K ∞ f S := (hf.mono inter_subset_right).contMDiffOn
  have hF : ContMDiffAt J I ∞ F z :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).comp hfS hmap).contMDiffAt
      (hS.mem_nhds hzS)
  have hg : ContMDiffAt J 𝓘(ℝ,Fin 3 → ℝ) ∞ g z := by
    apply (ContMDiffAt.subtypeVal_comp_iff (DR01.actualOpenBoundary x d n hn O) g z).mp
    apply SC22Deck.boundaryLift_contMDiffAt x d n hn J (fun y => (g y).val) z
    exact contMDiff_subtype_val.contMDiffAt.comp z (hF.congr_of_eventuallyEq hvalev)
  have hfin : f z ∈ e.target := hmap hzS
  have hExt : MDifferentiableWithinAt K I e.symm (range I) (f z) :=
    (contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) p hfin).mdifferentiableWithinAt
      (by simp)
  have hfDiff : MDifferentiableWithinAt J K f S z :=
    (hfS z hzS).mdifferentiableWithinAt (by simp)
  have hcompose := mfderivWithin_comp (I := J) (I' := K) (I'' := I) z
    hExt hfDiff (fun y hy => extChartAt_target_subset_range p (hmap hy))
    (hS.uniqueMDiffWithinAt hzS)
  have hDerivative :
      mfderiv J I (fun y => DR01.localBoundaryInclusion x d n hn O (g y)) z =
        (mfderivWithin K I e.symm (range I) (f z)).comp (fderiv ℝ f z) := by
    calc
      _ = mfderiv J I F z := hvalev.mfderiv_eq
      _ = mfderivWithin J I F S z := (mfderivWithin_of_mem_nhds (hS.mem_nhds hzS)).symm
      _ = (mfderivWithin K I e.symm (range I) (f z)).comp (mfderivWithin J K f S z) := hcompose
      _ = _ := by
        rw [mfderivWithin_of_mem_nhds (hS.mem_nhds hzS), mfderiv_eq_fderiv]
        rfl
  let inc := DR01.localBoundaryInclusion x d n hn O
  have hi := (DR01.localBoundaryInclusion_smooth x d n hn O).mdifferentiable (by simp)
  have hBoundaryChain := mfderiv_comp (I := J) (I' := 𝓘(ℝ,Fin 3 → ℝ)) (I'' := I)
    z (hi (g z)) (hg.mdifferentiableAt (by simp))
  have hFactor :
      (mfderivWithin K I e.symm (range I) (f z)).comp (fderiv ℝ f z) =
        (mfderiv 𝓘(ℝ,Fin 3 → ℝ) I inc (g z)).comp
          (mfderiv J 𝓘(ℝ,Fin 3 → ℝ) g z) :=
    hDerivative.symm.trans hBoundaryChain
  have htrace : DR01.localTrace x d n hn O k a.val = 0 := a.property
  apply ContinuousAlternatingMap.ext
  intro v
  have hv := congrArg (fun b : DR01.localBoundaryForms x d n hn O k =>
    b.val (g z) (fun i => mfderiv J 𝓘(ℝ,Fin 3 → ℝ) g z (v i))) htrace
  change a.val.val (DR01.localBoundaryInclusion x d n hn O (g z)) (fun i =>
    mfderiv 𝓘(ℝ,Fin 3 → ℝ) I inc (g z)
      (mfderiv J 𝓘(ℝ,Fin 3 → ℝ) g z (v i))) = 0 at hv
  change a.val.val (e.symm (f z)) (fun i =>
    mfderivWithin K I e.symm (range I) (f z) (fderiv ℝ f z (v i))) = 0
  have hvbase : a.val.val (F z) (fun i =>
      mfderiv 𝓘(ℝ,Fin 3 → ℝ) I inc (g z)
        (mfderiv J 𝓘(ℝ,Fin 3 → ℝ) g z (v i))) = 0 := by
    let A : O → E4 [⋀^Fin k]→L[ℝ] ℂ := fun q => by exact a.val.val q
    have hforms := congrArg A (hval z hzS)
    change a.val.val (DR01.localBoundaryInclusion x d n hn O (g z)) = a.val.val (F z) at hforms
    rw [hforms] at hv
    exact hv
  exact (congrArg (fun L : IF01.Coordinates m →L[ℝ] E4 =>
    a.val.val (F z) (fun i => L (v i))) hFactor).trans hvbase

theorem relative_affineReadback_zero (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (O))).obj (Opposite.op ⦋m⦌))
    (hs : letI := capFilledChartedSpace x d n hn
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋m⦌) s)
    (a : DR01.localRelative x d n hn O k)
    (hB : ∀ w : StdSimplex ℝ (Fin (m+1)),
      (TopCat.toSSetObjEquiv (TopCat.of (O)) (Opposite.op ⦋m⦌) s) w ∈
        localFace x d n hn O)
    (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
    (halpha : ContinuousOn alpha (IF01.coordinateSimplex m))
    (hread : letI := capFilledChartedSpace x d n hn
      letI := capFilledIsManifold x d n hn
      ActualAffineReadback O m k s a.val alpha) :
    EqOn alpha 0 (IF01.coordinateSimplex m) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hzero : ∀ z ∈ interior (IF01.coordinateSimplex m), alpha z = 0 := by
    intro z hz
    obtain ⟨p,U,hU,hzU,f,hf,hsrc,hr⟩ :=
      actual_local_affine_extension O m s hs z (interior_subset hz)
    have hf' : ContDiffOn ℝ ∞ f U := fun y hy => (hf y hy).contDiffWithinAt
    rw [hread p U hU f hf' hsrc hr z (interior_subset hz) hzU]
    exact relative_local_coefficient_zero x d n hn O m k s a hB p U hU f hf' hsrc hr z hz hzU
  intro z hz
  apply affine_closed_continuous_gluing m univ univ isOpen_univ isOpen_univ
    alpha (fun _ => 0) (halpha.mono inter_subset_left) continuousOn_const
    (fun y hy _ _ => hzero y hy) z hz (mem_univ z) (mem_univ z)

theorem relative_simplexIntegral_zero (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (O))).obj (Opposite.op ⦋k⦌))
    (hs : letI := capFilledChartedSpace x d n hn
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) s)
    (a : DR01.localRelative x d n hn O k)
    (hB : ∀ w : StdSimplex ℝ (Fin (k+1)),
      (TopCat.toSSetObjEquiv (TopCat.of (O)) (Opposite.op ⦋k⦌) s) w ∈
        localFace x d n hn O) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    simplexIntegral O k s hs a.val = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hz := relative_affineReadback_zero x d n hn O k k s hs a hB
    (simplexCoefficient O k k s hs a.val)
    (simplexCoefficient_smooth O k k s hs a.val).continuousOn
    (simplexCoefficient_readback O k k s hs a.val)
  unfold simplexIntegral
  rw [coefficientIntegral_congr k _ _ hz]
  simp [coefficientIntegral]

#print axioms relative_local_coefficient_zero
#print axioms relative_affineReadback_zero
#print axioms relative_simplexIntegral_zero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
