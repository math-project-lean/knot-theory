import KnotHolonomy.ProofExecution20261113.TrivialFramedSU2Bundle
import KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

noncomputable section
open Set Function Filter Bundle Manifold Module Topology
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.TrivialNormalReduction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.ASDReference
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
open KnotHolonomy.ProofExecution20261113
universe u

run_cmd do let err ← IO.getStderr; err.putStrLn "B71_BOUNDARY:BEGIN:NOT_PASS"; err.flush

private def firstProjection : SU2Model →L[ℂ] SU2Model :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℂ 0)

private theorem firstProjection_apply (v : SU2Model) :
    firstProjection v = (v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
  rfl

private theorem firstProjection_idempotent (v : SU2Model) :
    firstProjection (firstProjection v) = firstProjection v := by
  simp [firstProjection_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply]

private theorem firstProjection_hermitian (v w : SU2Model) :
    inner ℂ (firstProjection v) w = inner ℂ v (firstProjection w) := by
  rw [firstProjection_apply, firstProjection_apply, inner_smul_left, inner_smul_right,
    EuclideanSpace.basisFun_inner, ← inner_conj_symm v (EuclideanSpace.basisFun (Fin 2) ℂ 0),
    EuclideanSpace.basisFun_inner]
  simp [mul_comm]

run_cmd do let err ← IO.getStderr; err.putStrLn "B71_BOUNDARY:ALGEBRA:NOT_PASS"; err.flush

section Construction
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
private abbrev E0 := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G

private theorem outer_all :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ q : Completion.Ambient d, q ∈ (E0.{u} G).outer.baseSet := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q
  rw [(TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G).2.1]
  exact Set.mem_univ q

private def C :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ q : Completion.Ambient d, (E0.{u} G).AmbientFiber q →L[ℂ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q
  exact (E0.{u} G).outer.continuousLinearMapAt ℂ q

private def S :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ q : Completion.Ambient d, SU2Model →L[ℂ] (E0.{u} G).AmbientFiber q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q
  exact (E0.{u} G).outer.symmL ℂ q

private theorem C_S :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : Completion.Ambient d) (v : SU2Model), C.{u} G q (S.{u} G q v) = v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q v
  exact Trivialization.continuousLinearMapAt_symmL (R := ℂ) (E0.{u} G).outer (outer_all.{u} G q) v

private theorem S_C :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : Completion.Ambient d) (v : (E0.{u} G).AmbientFiber q), S.{u} G q (C.{u} G q v) = v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q v
  exact Trivialization.symmL_continuousLinearMapAt (R := ℂ) (E0.{u} G).outer (outer_all.{u} G q) v

private def projection (q : Completion.Ambient d) :
    (E0.{u} G).AmbientFiber q →L[ℂ] (E0.{u} G).AmbientFiber q :=
  (S.{u} G q).comp (firstProjection.comp (C.{u} G q))

private theorem projection_on_frame (q : Completion.Ambient d) (v : SU2Model) :
    projection.{u} G q (S.{u} G q v) = S.{u} G q (firstProjection v) := by
  simp only [projection, ContinuousLinearMap.comp_apply, C_S]

private theorem projection_idempotent (q : Completion.Ambient d) (v : (E0.{u} G).AmbientFiber q) :
    projection.{u} G q (projection.{u} G q v) = projection.{u} G q v := by
  simp only [projection, ContinuousLinearMap.comp_apply, C_S, firstProjection_idempotent]

private theorem frame_inner :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : Completion.Ambient d) (v w : SU2Model),
      inner ℂ (S.{u} G q v) (S.{u} G q w) = inner ℂ v w := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q v w
  exact (TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G).2.2.2.1 q v w

private theorem projection_hermitian (q : Completion.Ambient d)
    (v w : (E0.{u} G).AmbientFiber q) :
    inner ℂ (projection.{u} G q v) w = inner ℂ v (projection.{u} G q w) := by
  rw [← S_C.{u} G q v, ← S_C.{u} G q w]
  simp only [projection_on_frame, frame_inner, firstProjection_hermitian]

private def rangeEquiv (q : Completion.Ambient d) :
    ℂ ≃ₗ[ℂ] LinearMap.range (projection.{u} G q).toLinearMap where
  toFun z := ⟨S.{u} G q (z • EuclideanSpace.basisFun (Fin 2) ℂ 0), by
    refine ⟨S.{u} G q (z • EuclideanSpace.basisFun (Fin 2) ℂ 0), ?_⟩
    simp [projection_on_frame, firstProjection_apply,
      EuclideanSpace.basisFun_apply, PiLp.single_apply]⟩
  invFun y := C.{u} G q y.val 0
  left_inv z := by
    simp [C_S, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  right_inv y := by
    apply Subtype.ext
    change S.{u} G q ((C.{u} G q y.val 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0) = y.val
    obtain ⟨x, hx⟩ := y.property
    change projection.{u} G q x = y.val at hx
    have hy : (C.{u} G q y.val) = firstProjection (C.{u} G q x) := by
      rw [← hx]
      simp only [projection, ContinuousLinearMap.comp_apply, C_S]
    rw [hy, ← hx]
    simp [projection, ContinuousLinearMap.comp_apply, C_S, firstProjection_apply, firstProjection_idempotent]
  map_add' z w := by
    apply Subtype.ext
    simp [add_smul, map_add]
  map_smul' a z := by
    apply Subtype.ext
    simp [smul_smul, map_smul]

private theorem projection_rank_one (q : Completion.Ambient d) :
    Module.finrank ℂ (LinearMap.range (projection.{u} G q).toLinearMap) = 1 := by
  rw [← (rangeEquiv.{u} G q).finrank_eq, Module.finrank_self]

run_cmd do let err ← IO.getStderr; err.putStrLn "B71_BOUNDARY:RANK:NOT_PASS"; err.flush

private theorem projection_smooth (U : TopologicalSpace.Opens (Completion.Ambient d)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := (E0.{u} G).bundle.normedFiber
    letI := (E0.{u} G).bundle.totalTopology
    letI : ∀ q, TopologicalSpace ((E0.{u} G).AmbientFiber q) := fun q => inferInstance
    letI : FiberBundle SU2Model (E0.{u} G).AmbientFiber := (E0.{u} G).bundle.fiberBundle
    let inc : C(U, Completion.Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
    letI := FiberBundle.pullback (F := SU2Model) (E := (E0.{u} G).AmbientFiber) inc
    letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
      (F := SU2Model) (E := ((inc : U → Completion.Ambient d) *ᵖ (E0.{u} G).AmbientFiber))
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun z : TotalSpace SU2Model ((inc : U → Completion.Ambient d) *ᵖ (E0.{u} G).AmbientFiber) =>
        (⟨z.proj, projection.{u} G z.proj.val z.snd⟩ :
          TotalSpace SU2Model ((inc : U → Completion.Ambient d) *ᵖ (E0.{u} G).AmbientFiber))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := (E0.{u} G).bundle.normedFiber
  letI := (E0.{u} G).bundle.hermitianFiber
  letI := (E0.{u} G).bundle.realNormedFiber
  letI := (E0.{u} G).bundle.scalarTower
  letI := (E0.{u} G).bundle.totalTopology
  letI := (E0.{u} G).bundle.fiberBundle
  letI := (E0.{u} G).bundle.realVectorBundle
  letI := (E0.{u} G).bundle.smoothVectorBundle
  let inc : C(U, Completion.Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
  letI := FiberBundle.pullback (F := SU2Model) (E := (E0.{u} G).AmbientFiber) inc
  letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
    (F := SU2Model) (E := ((inc : U → Completion.Ambient d) *ᵖ (E0.{u} G).AmbientFiber))
  let f : ContMDiffMap (𝓡 4) (𝓡 4) U (Completion.Ambient d) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  letI : ContMDiffVectorBundle ∞ SU2Model
      ((inc : U → Completion.Ambient d) *ᵖ (E0.{u} G).AmbientFiber) (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model (E0.{u} G).AmbientFiber (𝓡 4) f
  let e := (E0.{u} G).outer.pullback inc
  letI : MemTrivializationAtlas e := ⟨⟨(E0.{u} G).outer, inferInstance, rfl⟩⟩
  have he : ∀ z : TotalSpace SU2Model
      ((inc : U → Completion.Ambient d) *ᵖ (E0.{u} G).AmbientFiber), z ∈ e.source := by
    intro z
    rw [e.mem_source]
    change z.proj.val ∈ (E0.{u} G).outer.baseSet
    exact outer_all.{u} G z.proj.val
  have he_coord : ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun z => (e z).2) := by
    exact ((e.contMDiff_iff he).1 contMDiff_id).2
  have hq : ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun z => firstProjection (e z).2) := by
    exact ((firstProjection.restrictScalars ℝ).contDiff.comp_contMDiff he_coord)
  apply (e.contMDiff_iff (fun z => he _)).2
  constructor
  · exact contMDiff_proj _
  · convert hq using 1
    funext z
    change ((E0.{u} G).outer ⟨z.proj.val, projection.{u} G z.proj.val z.snd⟩).2 =
      firstProjection (((E0.{u} G).outer ⟨z.proj.val, z.snd⟩).2)
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ) (E0.{u} G).outer
      (outer_all.{u} G z.proj.val), ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ)
      (E0.{u} G).outer (outer_all.{u} G z.proj.val)]
    change C.{u} G z.proj.val (projection.{u} G z.proj.val z.snd) =
      firstProjection (C.{u} G z.proj.val z.snd)
    simp only [projection, ContinuousLinearMap.comp_apply, C_S]

run_cmd do let err ← IO.getStderr; err.putStrLn "B71_BOUNDARY:SMOOTH:NOT_PASS"; err.flush

def TrivialNormalReductionSpec :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d)) (R : NormalReduction (E0.{u} G)), Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro U R
  exact R.neighborhood = U ∧
    ∀ (q : R.neighborhood) (v : SU2Model),
      R.projection q ((E0.{u} G).outer.symmL ℂ q.val v) =
        (E0.{u} G).outer.symmL ℂ q.val
          ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0)

end Construction

theorem trivialNormalReductionExists : ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d), letI := G.ambientCharts; letI := G.ambientManifold; ∀ (U : TopologicalSpace.Opens (Completion.Ambient d)) (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set (Completion.Ambient d))), ∃ R : ASDReference.NormalReduction (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G), TrivialNormalReductionSpec G U R ∧ ASDCharacteristicNumbers.ReductionEndCondition (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G) R := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro U hU
  let R : NormalReduction (E0.{u} G) :=
    { neighborhood := U
      contains_surface := hU
      projection := fun q => projection.{u} G q.val
      idempotent := fun q => projection_idempotent.{u} G q.val
      hermitian := fun q => projection_hermitian.{u} G q.val
      rank_one := fun q => projection_rank_one.{u} G q.val
      smooth := projection_smooth.{u} G U }
  refine ⟨R, ?_, ?_⟩
  · constructor
    · rfl
    · intro q v
      change projection.{u} G q.val (S.{u} G q.val v) =
        S.{u} G q.val ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0)
      rw [projection_on_frame, firstProjection_apply]
  · constructor
    · intro p
      refine ⟨outer_all.{u} G _, ?_⟩
      intro v
      change projection.{u} G (Completion.surfaceMap d (Completion.outerSurfaceEnd d p))
          (S.{u} G (Completion.surfaceMap d (Completion.outerSurfaceEnd d p)) v) =
        S.{u} G (Completion.surfaceMap d (Completion.outerSurfaceEnd d p))
          ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0)
      rw [projection_on_frame, firstProjection_apply]
    · intro p
      have hinner : (E0.{u} G).inner = (E0.{u} G).outer :=
        (TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G).2.2.1
      simp only [hinner]
      refine ⟨outer_all.{u} G _, ?_⟩
      intro v
      change projection.{u} G (Completion.surfaceMap d (Completion.innerSurfaceEnd d p))
          (S.{u} G (Completion.surfaceMap d (Completion.innerSurfaceEnd d p)) v) =
        S.{u} G (Completion.surfaceMap d (Completion.innerSurfaceEnd d p))
          ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0)
      rw [projection_on_frame, firstProjection_apply]

def trivialNormalReduction :
    ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
      letI := G.ambientCharts
      letI := G.ambientManifold
      ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
        (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set (Completion.Ambient d))),
        NormalReduction (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G) := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro U hU
  exact Classical.choose (trivialNormalReductionExists.{u} G U hU)

theorem trivialNormalReduction_spec : ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d), letI := G.ambientCharts; letI := G.ambientManifold; ∀ (U : TopologicalSpace.Opens (Completion.Ambient d)) (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set (Completion.Ambient d))), TrivialNormalReductionSpec.{u} G U (trivialNormalReduction.{u} G U hU) ∧ ASDCharacteristicNumbers.ReductionEndCondition (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G) (trivialNormalReduction.{u} G U hU) := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro U hU
  exact Classical.choose_spec (trivialNormalReductionExists.{u} G U hU)

theorem trivialNormalReduction_full_value : ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d), letI := G.ambientCharts; letI := G.ambientManifold; trivialNormalReduction.{u} G = fun (U : TopologicalSpace.Opens (Completion.Ambient d)) (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set (Completion.Ambient d))) => Classical.choose (trivialNormalReductionExists.{u} G U hU) := by
  intro K d G
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B71_BOUNDARY:WHOLE:NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B71_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.TrivialNormalReduction
