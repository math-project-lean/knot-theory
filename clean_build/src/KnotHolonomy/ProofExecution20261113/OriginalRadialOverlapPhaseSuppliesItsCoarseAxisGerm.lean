import KnotHolonomy.ProofExecution20261113.OriginalKillingCocycleBuildsItsSmoothCoarseBundle
import KnotHolonomy.ProofExecution20261113.OriginalNativeTubeTransitionsPreserveNormalRays
import KnotHolonomy.ProofExecution20261113.OriginalRadialOverlapAcrossPhysicalChartsHasItsAxisPhase

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalRadialOverlapPhaseSuppliesItsCoarseAxisGerm

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B879:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B854_B865_B870_PARENTS"

private abbrev E4 := S4StereographicMetric.E4
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def basePoint (x : E4) : E2 := !₂[x 0,x 1]
private def embedAxis (y : E2) : E4 := !₂[y 0,y 1,0,0]

private theorem basePoint_smooth : ContDiff ℝ ∞ basePoint := by
  let L : E4 →L[ℝ] E2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hL : (L : E4 → E2) = basePoint := by
    funext x
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> norm_num [L,basePoint,PiLp.proj_apply,PiLp.single_apply,
      ContinuousLinearMap.smulRight_apply,PiLp.smul_apply,smul_eq_mul]
  rw [← hL]
  exact L.contDiff

private theorem basePoint_embedAxis (y : E2) : basePoint (embedAxis y) = y := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

run_cmd recordBoundary "EXACT_FIRST_TWO_COORDINATES_SMOOTH"

theorem the_original_radial_overlap_phase_supplies_its_coarse_axis_germ :
let S := S4StereographicMetric.S4;
let E4 := S4StereographicMetric.E4;
let E2 := EuclideanSpace ℝ (Fin 2);
let K := Matrix (Fin 2) (Fin 2) ℂ;
let base := fun x : E4 => (!₂[x 0,x 1] : E2);
let emb := fun u : E2 => (!₂[u 0,u 1,0,0] : E4);
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let power := fun (ν : ℕ) (z : ℂ) => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν;
let Q := fun (ν : ℕ) (x : E4) =>
  (!₂[x 0,x 1,(power ν (z4 x)).re,(power ν (z4 x)).im] : E4);
∀ (ν : ℕ) (q : ContinuousMap S S) (T : Set S) (hT : IsOpen T),
  let Tube : TopologicalSpace.Opens S := ⟨T,hT⟩;
  ∀ (axisProj : Tube → S), IsOpenMap q →
  ∀ (D : Set E4) (N : E4 → S) (R : S → E4),
    IsOpen (N '' D) → ContMDiffOn (𝓡 4) 𝓘(ℝ,E4) ∞ R (N '' D) →
    (∀ x ∈ D, R (N x) = x) → (∀ p ∈ N '' D, R p ∈ D ∧ N (R p) = p) →
    (∀ x ∈ D, ∃ hx : N x ∈ T, axisProj ⟨N x,hx⟩ = N (emb (base x))) →
    (∀ x ∈ D, Q ν x ∈ D ∧ q (N x) = N (Q ν x)) →
    ∀ (O : Set E4) (g : S → K) (phase : Fin 2 → E2 → ℂ), IsOpen O → O ⊆ D →
      (∀ i : Fin 2, ContDiffOn ℝ ∞ (phase i) (emb ⁻¹' O)) →
      (∀ x ∈ O, emb (base x) ∈ O ∧ g (N x) = Matrix.diagonal (fun i => phase i (base x))) →
      ∀ y ∈ q '' (N '' O),
        ∃ (W Z : Set S) (hW : W ⊆ T) (t : Fin 2 → S → ℂ),
          IsOpen W ∧ y ∈ W ∧ W ⊆ q '' (N '' O) ∧ IsOpen Z ∧
          (∀ (p : S) (hp : p ∈ W), axisProj ⟨p,hW hp⟩ ∈ Z) ∧
          (∀ i : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (t i) Z) ∧
          (∀ i p, t i p = phase i (base (R p))) ∧
          ∀ x ∈ N '' O, q x ∈ W → ∃ hx : x ∈ T,
            g x = Matrix.diagonal (fun i => t i (axisProj ⟨x,hx⟩)) := by
  intro S E4' E2' K base emb z4 power Q ν q T hT Tube axisProj hqOpen D N R
    hDOpen hRSmooth hLeft hRight hProjection hQuot O g phase hO hOD hPhaseSmooth hPhase y hy
  let Z : Set S := N '' O
  let W : Set S := q '' Z
  have hZSub : Z ⊆ N '' D := Set.image_mono hOD
  have hZEq : Z = N '' D ∩ R ⁻¹' O := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨x,hOD hx,rfl⟩,?_⟩
      change R (N x) ∈ O
      rwa [hLeft x (hOD hx)]
    · rintro ⟨hp,hpO⟩
      exact ⟨R p,hpO,(hRight p hp).2⟩
  have hZ : IsOpen Z := by
    rw [hZEq]
    exact hRSmooth.continuousOn.isOpen_inter_preimage hDOpen hO
  have hW : W ⊆ T := by
    rintro p ⟨z,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨hxQ,hq⟩ := hQuot x (hOD hx)
    obtain ⟨hTQ,_⟩ := hProjection (Q ν x) hxQ
    rw [hq]
    exact hTQ
  have hProjected (p : S) (hp : p ∈ W) : axisProj ⟨p,hW hp⟩ ∈ Z := by
    have hpT : p ∈ T := hW hp
    change axisProj ⟨p,hpT⟩ ∈ Z
    obtain ⟨z,⟨x,hx,hxz⟩,hzp⟩ := hp
    obtain ⟨hxQ,hq⟩ := hQuot x (hOD hx)
    obtain ⟨hTQ,hRead⟩ := hProjection (Q ν x) hxQ
    have hpEq : p = N (Q ν x) :=
      hzp.symm.trans ((congrArg q hxz.symm).trans hq)
    have hTubeEq : (⟨p,hpT⟩ : Tube) = ⟨N (Q ν x),hTQ⟩ := Subtype.ext hpEq
    have hBase : base (Q ν x) = base x := rfl
    rw [hTubeEq,hRead,hBase]
    exact ⟨emb (base x),(hPhase x hx).1,rfl⟩
  let t : Fin 2 → S → ℂ := fun i p => phase i (base (R p))
  have hBaseMap : MapsTo (fun p => base (R p)) Z (emb ⁻¹' O) := by
    rintro p ⟨x,hx,rfl⟩
    change emb (base (R (N x))) ∈ O
    rw [hLeft x (hOD hx)]
    exact (hPhase x hx).1
  have hBaseSmooth : ContMDiffOn (𝓡 4) 𝓘(ℝ,E2') ∞ (fun p => base (R p)) Z :=
    basePoint_smooth.contMDiff.comp_contMDiffOn (hRSmooth.mono hZSub)
  have ht (i : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (t i) Z :=
    (hPhaseSmooth i).contMDiffOn.comp hBaseSmooth hBaseMap
  refine ⟨W,Z,hW,t,hqOpen Z hZ,hy,subset_rfl,hZ,hProjected,ht,fun _ _ => rfl,?_⟩
  rintro p ⟨x,hx,rfl⟩ _
  obtain ⟨hp,hProjectionAt⟩ := hProjection x (hOD hx)
  refine ⟨hp,(hPhase x hx).2.trans ?_⟩
  apply congrArg Matrix.diagonal
  funext i
  change phase i (base x) = phase i (base (R (axisProj ⟨N x,hp⟩)))
  rw [hProjectionAt,hLeft _ (hOD (hPhase x hx).1)]
  exact congrArg (phase i) (basePoint_embedAxis (base x)).symm

run_cmd recordBoundary "ACTUAL_OPEN_TUBE_AND_COARSE_AXIS_PHASE"

end KnotHolonomy.ProofExecution20261113.OriginalRadialOverlapPhaseSuppliesItsCoarseAxisGerm
