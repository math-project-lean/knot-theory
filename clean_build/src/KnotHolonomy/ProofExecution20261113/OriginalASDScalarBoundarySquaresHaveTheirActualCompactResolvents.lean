import KnotHolonomy.ProofExecution20261113.OriginalASDScalarProjectionPreservesTheActualBoundaryHessianForm
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryHessianGraphsHaveTheirActualCompactInclusions
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBoundaryHasItsActualSquaredGraphResolvent

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarBoundarySquaresHaveTheirActualCompactResolvents

universe u

universe v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1117:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3385356cd8d0_B1117_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

section GraphCalculus

variable {L : Type u} {E : Type v}
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Composition of the original graph with itself through the common intermediate value. -/
private def squareGraph (H : E →ₗ.[ℝ] E) : Submodule ℝ (E × E) where
  carrier := {p | ∃ y : E, (p.1,y) ∈ H.graph ∧ (y,p.2) ∈ H.graph}
  zero_mem' := ⟨0,H.graph.zero_mem,H.graph.zero_mem⟩
  add_mem' := by
    rintro p q ⟨y,hy₁,hy₂⟩ ⟨w,hw₁,hw₂⟩
    exact ⟨y+w,H.graph.add_mem hy₁ hw₁,H.graph.add_mem hy₂ hw₂⟩
  smul_mem' := by
    rintro c p ⟨y,hy₁,hy₂⟩
    exact ⟨c • y,H.graph.smul_mem c hy₁,H.graph.smul_mem c hy₂⟩

private theorem full_resolvent_stays_in_scalar_range
    (H : E →ₗ.[ℝ] E) (ι : L →ₗᵢ[ℝ] E) (ρ : E →L[ℝ] L)
    (R D : E →L[ℝ] E) (hRet : ∀ f, ρ (ι f) = f)
    (hAdj : ∀ f x, inner ℝ (ι f) x = inner ℝ f (ρ x))
    (hSplit : ∀ x y : E, (x,y) ∈ H.graph →
      ∃ v : E, (ι (ρ x),v) ∈ H.graph ∧ (x - ι (ρ x),y-v) ∈ H.graph ∧
        inner ℝ v (y-v) = 0 ∧ ‖v‖ ≤ ‖y‖)
    (hGraph : ∀ f : E, (R f,D f) ∈ H.graph ∧ (D f,f-R f) ∈ H.graph)
    (hForm : ∀ f x y : E, (x,y) ∈ H.graph →
      inner ℝ (R f) x + inner ℝ (D f) y = inner ℝ f x)
    (f : L) : ι (ρ (R (ι f))) = R (ι f) := by
  let x := R (ι f)
  let y := D (ι f)
  obtain ⟨v,_,hRemainder,hOrth,_⟩ := hSplit x y (hGraph (ι f)).1
  let xperp := x - ι (ρ x)
  let yperp := y - v
  have hRho : ρ xperp = 0 := by
    simp only [xperp, map_sub, hRet, sub_self]
  have hxOrth : inner ℝ (ι (ρ x)) xperp = 0 := by
    rw [hAdj,hRho,inner_zero_right]
  have hTest := hForm (ι f) xperp yperp hRemainder
  have hX : inner ℝ x xperp = ‖xperp‖ ^ 2 := calc
    _ = inner ℝ xperp xperp + inner ℝ (ι (ρ x)) xperp := by
      rw [← inner_add_left, show xperp + ι (ρ x) = x from sub_add_cancel ..]
    _ = _ := by rw [real_inner_self_eq_norm_sq,hxOrth,add_zero]
  have hY : inner ℝ y yperp = ‖yperp‖ ^ 2 := calc
    _ = inner ℝ yperp yperp + inner ℝ v yperp := by
      rw [← inner_add_left, show yperp + v = y from sub_add_cancel ..]
    _ = _ := by rw [real_inner_self_eq_norm_sq,show inner ℝ v yperp = 0 from hOrth,add_zero]
  change inner ℝ x xperp + inner ℝ y yperp = inner ℝ (ι f) xperp at hTest
  rw [hX,hY,hAdj,hRho,inner_zero_right] at hTest
  have hxZero : ‖xperp‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖yperp‖]
  have hxperp : xperp = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hxZero)
  exact (sub_eq_zero.mp hxperp).symm

run_cmd recordBoundary "ACTUAL_VARIATIONAL_REMAINDER_FORCES_SCALAR_RANGE"

private theorem scalar_compact_resolvent_on_its_pulled_back_graph
    (H : E →ₗ.[ℝ] E) (ι : L →ₗᵢ[ℝ] E) (ρ : E →L[ℝ] L)
    (Rfull D : E →L[ℝ] E)
    (hRet : ∀ f, ρ (ι f) = f)
    (hAdj : ∀ f x, inner ℝ (ι f) x = inner ℝ f (ρ x))
    (hCommutes : ∀ f, ι (ρ (Rfull (ι f))) = Rfull (ι f))
    (hNorm : ‖Rfull‖ ≤ 1) (hCompact : IsCompactOperator Rfull)
    (hGraph : ∀ f : E, (Rfull f,D f) ∈ H.graph ∧ (D f,f-Rfull f) ∈ H.graph)
    (hBack : ∀ x y z : E, (x,y) ∈ H.graph → (y,z) ∈ H.graph →
      Rfull (x+z) = x ∧ D (x+z) = y)
    (hSymm : ∀ f g : E, inner ℝ (Rfull f) g = inner ℝ f (Rfull g))
    (hEnergy : ∀ f : E, inner ℝ (Rfull f) f = ‖Rfull f‖^2 + ‖D f‖^2)
    (hInj : Function.Injective Rfull) :
    ∃ (T : L →ₗ.[ℝ] L) (R : L →L[ℝ] L),
      (∀ x z : L, (x,z) ∈ T.graph ↔ ∃ y : E, (ι x,y) ∈ H.graph ∧ (y,ι z) ∈ H.graph) ∧
      T.IsClosed ∧
      (∀ f x : L, R f = x ↔ (x,f-x) ∈ T.graph) ∧
      (∀ f g : L, inner ℝ (R f) g = inner ℝ f (R g)) ∧
      (∀ f : L, 0 ≤ inner ℝ (R f) f) ∧
      ‖R‖ ≤ 1 ∧ IsCompactOperator R ∧ Function.Injective R := by
  let G := (squareGraph H).comap (ι.toLinearMap.prodMap ι.toLinearMap)
  have hZero : (0,0) ∈ H.graph := H.graph.zero_mem
  have hSingle (p : L × L) (hp : p ∈ G) (h0 : p.1 = 0) : p.2 = 0 := by
    change ∃ y : E, (ι p.1,y) ∈ H.graph ∧ (y,ι p.2) ∈ H.graph at hp
    obtain ⟨y,hy,hz⟩ := hp
    have hy0 := H.mem_graph_snd_inj hy hZero (by rw [h0,map_zero])
    have hz0 := H.mem_graph_snd_inj hz hZero hy0
    exact ι.injective (hz0.trans (map_zero ι).symm)
  let T := G.toLinearPMap
  have hT (x z : L) :
      (x,z) ∈ T.graph ↔ ∃ y : E, (ι x,y) ∈ H.graph ∧ (y,ι z) ∈ H.graph := by
    change (x,z) ∈ G.toLinearPMap.graph ↔ _
    rw [G.toLinearPMap_graph_eq hSingle]
    rfl
  let R := ρ.comp (Rfull.comp ι.toContinuousLinearMap)
  have hComm (f : L) : ι (R f) = Rfull (ι f) := hCommutes f
  have hInverse (f x : L) : R f = x ↔ (x,f-x) ∈ T.graph := by
    rw [hT]
    constructor
    · intro h
      have hFull : Rfull (ι f) = ι x := (hComm f).symm.trans (congrArg ι h)
      obtain ⟨h1,h2⟩ := hGraph (ι f)
      rw [hFull] at h1 h2
      exact ⟨D (ι f),h1,by simpa only [map_sub] using h2⟩
    · rintro ⟨y,hy,hz⟩
      have hf : ι x + ι (f-x) = ι f := by
        rw [← map_add, show x+(f-x)=f by abel]
      apply ι.injective
      rw [hComm, ← hf]
      exact (hBack (ι x) y (ι (f-x)) hy hz).1
  have hClosed : T.IsClosed := by
    have hSet : (T.graph : Set (L × L)) = {p | R (p.1+p.2) = p.1} := by
      ext ⟨x,z⟩
      change (x,z) ∈ T.graph ↔ R (x+z) = x
      rw [hInverse, show x+z-x=z by abel]
    change IsClosed (T.graph : Set (L × L))
    rw [hSet]
    exact isClosed_eq (R.continuous.comp (continuous_fst.add continuous_snd)) continuous_fst
  have hInner (f g : L) : inner ℝ (R f) g = inner ℝ (Rfull (ι f)) (ι g) := by
    rw [← hComm,hAdj,hRet]
  refine ⟨T,R,hT,hClosed,hInverse,?_,?_,?_,?_,?_⟩
  · intro f g
    calc
      inner ℝ (R f) g = inner ℝ (Rfull (ι f)) (ι g) := hInner f g
      _ = inner ℝ (ι f) (Rfull (ι g)) := hSymm (ι f) (ι g)
      _ = inner ℝ f (R g) := by rw [← hComm,hAdj,hRet]
  · intro f
    rw [hInner,hEnergy]
    positivity
  · apply R.opNorm_le_bound zero_le_one
    intro f
    rw [← ι.norm_map (R f),hComm]
    exact (Rfull.le_opNorm (ι f)).trans (by
      rw [ι.norm_map]
      exact mul_le_mul_of_nonneg_right hNorm (norm_nonneg f))
  · exact (hCompact.comp_clm ι.toContinuousLinearMap).clm_comp ρ
  · intro f g hfg
    apply ι.injective
    apply hInj
    rw [← hComm f, ← hComm g, hfg]

run_cmd recordBoundary "ACTUAL_SQUARE_PULLBACK_AND_COMPACT_RESOLVENT"

end GraphCalculus

theorem the_same_original_scalar_boundary_squares_have_compact_positive_resolvents :
∀ (a b omega : ℝ),
  0 < a → a < b → b < 1 / 2 → omega ∈ Icc a b →
  ∃ N : ℕ, 0 < N ∧
    ∀ (ν : ℕ), N ≤ ν → ∀ (ell : ℕ), (ν : ℝ) * omega = (ell : ℝ) →
    ∀ {K : Representative} {disk : ImmersedDisk K} (S : ASDSetup.Raw.{u} disk ν omega),
      ASDReference.BoundaryNormalForm ν ell S.boundary → S.BoundaryIsFlat →
      ∀ e : Bool,
        let Kb := ASDGeometry.endKnot (K := K) e;
        let A := S.boundary e;
        ∀ (z₀ : Circle) (hν : 0 < (ν : ℝ)),
          let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
          let μ := patchedConeMeasure Kb (ν : ℝ);
          let L := Lp SU2HilbertTrace.HilbertSU2 2 μ;
          let EndH := FixedCone.H Kb (ν : ℝ);
          let H := minimalHessian Kb hν z₀ A.val A.property.1 A.property.2;
          H.adjoint = H ∧
          ∃ (ι : L →ₗᵢ[ℝ] EndH) (ρ : EndH →L[ℝ] L) (T : L →ₗ.[ℝ] L) (R : L →L[ℝ] L),
            (∀ f : L, (fun p : B => ι f p) =ᵐ[μ] fun p => FixedCone.zeroFormInclusion (f p)) ∧
            (∀ x : EndH, (fun p : B => ρ x p) =ᵐ[μ] fun p => x p 0) ∧
            (∀ f : L, ρ (ι f) = f) ∧
            (∀ (f : L) (x : EndH), inner ℝ (ι f) x = inner ℝ f (ρ x)) ∧
            (∀ x z : L, (x,z) ∈ T.graph ↔ ∃ y : EndH, (ι x,y) ∈ H.graph ∧ (y,ι z) ∈ H.graph) ∧
            T.IsClosed ∧
            (∀ f x : L, R f = x ↔ (x,f-x) ∈ T.graph) ∧
            (∀ f g : L, inner ℝ (R f) g = inner ℝ f (R g)) ∧
            (∀ f : L, 0 ≤ inner ℝ (R f) f) ∧
            ‖R‖ ≤ 1 ∧ IsCompactOperator R ∧ Function.Injective R
:= by

  intro a b omega ha hab hb hω
  obtain ⟨N,hN,hBound⟩ :=
    OriginalASDBoundaryHessianGraphsHaveTheirActualCompactInclusions.the_same_actual_boundary_hessians_are_self_adjoint_with_compact_graph_inclusions
      a b omega ha hab hb hω
  refine ⟨N,hN,?_⟩
  intro ν hνN ell hωell K disk S hNF hFlat e Kb A z₀ hν B μ L EndH H
  obtain ⟨hSA,_,hGraphCompact⟩ := hBound ν hνN ell hωell S hNF e z₀ hν
  refine ⟨hSA,?_⟩
  obtain ⟨ι,ρ,hι,hρ,hRet,hAdj,hSplit⟩ :=
    OriginalASDScalarProjectionPreservesTheActualBoundaryHessianForm.the_actual_boundary_hessian_form_splits_orthogonally_by_scalar_degree
      S hFlat e hν z₀
  obtain ⟨Rfull,D,hNorm,hCompact,hGraph,hForm,hBack,hSymm,hEnergy,hInj⟩ :=
    OriginalASDNativeBoundaryHasItsActualSquaredGraphResolvent.the_actual_native_boundary_hessian_has_its_compact_squared_graph_resolvent
      S e hν z₀ hSA hGraphCompact
  have hComm := full_resolvent_stays_in_scalar_range H ι ρ Rfull D hRet hAdj hSplit hGraph hForm
  obtain ⟨T,R,hT,hClosed,hInverse,hRSymm,hPositive,hRNorm,hRCompact,hRInj⟩ :=
    scalar_compact_resolvent_on_its_pulled_back_graph H ι ρ Rfull D hRet hAdj hComm
      hNorm hCompact hGraph hBack hSymm hEnergy hInj
  exact ⟨ι,ρ,T,R,hι,hρ,hRet,hAdj,hT,hClosed,hInverse,hRSymm,hPositive,hRNorm,hRCompact,hRInj⟩

run_cmd recordBoundary "ACTUAL_PUBLIC_SCALAR_RESOLVENT_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarBoundarySquaresHaveTheirActualCompactResolvents
