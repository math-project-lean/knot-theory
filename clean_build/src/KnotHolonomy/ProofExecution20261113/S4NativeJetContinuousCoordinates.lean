import KnotHolonomy.ProofExecution20261113.S4RoundJetCoordinates
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open scoped _root_.Topology ContDiff
open Filter Function Bundle

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4NativeJetContinuousCoordinates

open Manifold Module Set KnotHolonomy.ProofExecution20261113
open scoped Manifold InnerProductSpace BigOperators ENNReal Bundle


universe u v

private abbrev Sphere4 := S4StereographicMetric.S4
private abbrev Model4 := S4StereographicMetric.E4
private abbrev Ambient5 := S4StereographicMetric.E5
private abbrev NativeTangent := fun p : Sphere4 => TangentSpace (𝓡 4) p
private abbrev Coord (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Blocks (n : ℕ) := PiLp 2 (fun _ : Fin 5 => Coord n)
private abbrev NativeJet (V : Sphere4 → Type u) [∀ p, NormedAddCommGroup (V p)]
    [∀ p, NormedSpace ℝ (V p)] := fun p : Sphere4 => NativeTangent p →L[ℝ] V p
private abbrev ModelJet (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  Model4 →L[ℝ] F
private abbrev projectedDirection (p : Sphere4) (i : Fin 5) :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B240:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9b463823ad8a_B240_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B240" then
    IO.FS.withFile "B240_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem ambientColumn_continuous :
    Continuous (fun t : Bundle.TotalSpace Model4 NativeTangent =>
      S4OutwardNativeOrientation.ambientColumn t.proj t.snd) := by
  have hi : ContMDiff (𝓡 4) 𝓘(ℝ, Ambient5) ∞ ((↑) : Sphere4 → Ambient5) :=
    contMDiff_coe_sphere
  have ht : ContMDiff (𝓡 4).tangent (𝓘(ℝ, Ambient5)).tangent ∞
      (tangentMap (𝓡 4) 𝓘(ℝ, Ambient5) ((↑) : Sphere4 → Ambient5)) :=
    hi.contMDiff_tangentMap (by simp)
  have hs : ContMDiff (𝓘(ℝ, Ambient5)).tangent 𝓘(ℝ, Ambient5) ∞
      (fun t : TangentBundle 𝓘(ℝ, Ambient5) Ambient5 => t.snd) :=
    contMDiff_snd_tangentBundle_modelSpace _ _
  have hValue : (fun t : Bundle.TotalSpace Model4 NativeTangent =>
      (tangentMap (𝓡 4) 𝓘(ℝ, Ambient5) ((↑) : Sphere4 → Ambient5) t).snd) =
      (fun t => S4OutwardNativeOrientation.ambientColumn t.proj t.snd) := by
    funext t
    cases t
    rfl
  simpa only [Function.comp_def, hValue] using hs.continuous.comp ht.continuous

private theorem projectedDirection_inner (p : Sphere4) (i : Fin 5) (w : NativeTangent p) :
    S4StereographicMetric.roundInner p (projectedDirection p i) w =
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (S4OutwardNativeOrientation.ambientColumn p w) := by
  change inner ℝ (S4OutwardNativeOrientation.ambientColumn p (projectedDirection p i))
    (S4OutwardNativeOrientation.ambientColumn p w) = _
  rw [S4NativeProjectedConnection.projection_values.1 p (EuclideanSpace.single i (1 : ℝ))]
  have hOrthogonal : inner ℝ (p : Ambient5)
      (S4OutwardNativeOrientation.ambientColumn p w) = 0 := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    exact (S4NativeProjectedConnection.ambientTangentEquiv p w).property
  simp [inner_sub_left, inner_smul_left, hOrthogonal]

private theorem tangent_coeff_continuousAt (p₀ : Sphere4) (b : Model4) (i : Fin 5) :
    ContinuousAt (fun p : Sphere4 =>
      S4StereographicMetric.roundInner p (projectedDirection p i)
        ((trivializationAt Model4 NativeTangent p₀).symmL ℝ p b)) p₀ := by
  let e := trivializationAt Model4 NativeTangent p₀
  have hp₀ : p₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt Model4 NativeTangent p₀
  have hNear := e.open_baseSet.mem_nhds hp₀
  have hGraph : Continuous (fun p : Sphere4 => (p, b)) :=
    continuous_id.prodMk continuous_const
  have hInvOn : ContinuousOn (fun p : Sphere4 =>
      Bundle.TotalSpace.mk' Model4 p (e.symm p b)) e.baseSet :=
    e.continuousOn_symm.comp' hGraph.continuousOn
      (fun _ hp => ⟨hp, Set.mem_univ b⟩)
  have hInv : ContinuousAt (fun p : Sphere4 =>
      Bundle.TotalSpace.mk' Model4 p (e.symmL ℝ p b)) p₀ := by
    apply ((hInvOn p₀ hp₀).continuousAt hNear).congr_of_eventuallyEq
    filter_upwards [hNear] with p hp
    rw [e.symmL_apply hp]
  have hAmb := ambientColumn_continuous.continuousAt.comp hInv
  have hConst : ContinuousAt (fun _ : Sphere4 => EuclideanSpace.single i (1 : ℝ)) p₀ :=
    continuousAt_const
  simpa only [Function.comp_def, projectedDirection_inner] using hConst.inner hAmb

/-- Evaluation on the four fixed model basis vectors controls the operator topology. -/
private theorem continuousAt_of_model_columns {α : Type*} [TopologicalSpace α] {x : α}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : α → ModelJet F)
    (hColumns : ∀ k : Fin 4, ContinuousAt
      (fun y => A y (EuclideanSpace.basisFun (Fin 4) ℝ k)) x) :
    ContinuousAt A x := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let rank (k : Fin 4) : F →L[ℝ] ModelJet F :=
    ContinuousLinearMap.smulRightL ℝ Model4 F (EuclideanSpace.proj k)
  have hSum : ContinuousAt (fun y => ∑ k : Fin 4, rank k (A y (b k))) x :=
    tendsto_finsetSum Finset.univ
      (fun k _ => (rank k).continuous.continuousAt.comp (hColumns k))
  apply hSum.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro y
  apply ContinuousLinearMap.ext
  intro w
  have hBasis : (∑ k : Fin 4, w k • b k) = w := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr w
  calc
    A y w = A y (∑ k : Fin 4, w k • b k) := congrArg (A y) hBasis.symm
    _ = ∑ k : Fin 4, w k • A y (b k) := by simp only [map_sum, map_smul]
    _ = (∑ k : Fin 4, rank k (A y (b k))) w := by
      simp only [_root_.sum_apply, rank, ContinuousLinearMap.smulRightL_apply_apply] <;> rfl

run_cmd recordBoundary "ACTUAL_TANGENT_AND_FINITE_OPERATOR_COORDINATES_END"

section LocalBundle

variable {V : Sphere4 → Type u} {F : Type v}
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
variable [TopologicalSpace (Bundle.TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

private theorem encoded_jet_continuous [∀ p, InnerProductSpace ℂ (V p)]
    (n : ℕ) (I : (p : Sphere4) → V p →ₗᵢ[ℂ] Coord n)
    (hI : Continuous (fun q : Bundle.TotalSpace F V => I q.proj q.snd)) :
    Continuous (fun q : Bundle.TotalSpace (ModelJet F) (NativeJet V) =>
      (WithLp.toLp 2 (fun i : Fin 5 => I q.proj (q.snd (projectedDirection q.proj i))) :
        Blocks n)) := by
  have hToLp : Continuous (fun x : Fin 5 → Coord n => (WithLp.toLp 2 x : Blocks n)) :=
    PiLp.continuous_toLp 2 _
  apply hToLp.comp
  apply continuous_pi
  intro i
  have hProj : Continuous (fun q : Bundle.TotalSpace (ModelJet F) (NativeJet V) => q.proj) :=
    FiberBundle.continuous_proj (ModelJet F) (NativeJet V)
  have hDirection : Continuous (fun q : Bundle.TotalSpace (ModelJet F) (NativeJet V) =>
      Bundle.TotalSpace.mk' Model4 q.proj (projectedDirection q.proj i)) :=
    (S4TwistedDiracSmooth.projected_constant_field_smooth
      (EuclideanSpace.single i (1 : ℝ))).continuous.comp hProj
  have hId : Continuous (fun q : Bundle.TotalSpace (ModelJet F) (NativeJet V) =>
      Bundle.TotalSpace.mk' (ModelJet F) q.proj q.snd) := continuous_id
  have hApplied : Continuous (fun q : Bundle.TotalSpace (ModelJet F) (NativeJet V) =>
      Bundle.TotalSpace.mk' F q.proj (q.snd (projectedDirection q.proj i))) :=
    hId.clm_bundle_apply hDirection
  exact hI.comp hApplied

run_cmd recordBoundary "GENUINE_HOM_ENCODER_END"

private theorem local_value_coordinate_continuousAt
    {α : Type*} [TopologicalSpace α] (p : α → Sphere4) (s : (y : α) → V (p y)) (y₀ : α)
    (hBase : ContinuousAt p y₀)
    (hTotal : ContinuousAt (fun y => Bundle.TotalSpace.mk' F (p y) (s y)) y₀) :
    ContinuousAt (fun y =>
      (trivializationAt F V (p y₀)).continuousLinearMapAt ℝ (p y) (s y)) y₀ := by
  let e := trivializationAt F V (p y₀)
  have hp : p y₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V (p y₀)
  have hPoint : Bundle.TotalSpace.mk' F (p y₀) (s y₀) ∈ e.source := e.mem_source.mpr hp
  have hCoordAt : ContinuousAt (fun z : Bundle.TotalSpace F V => (e z).2)
      (Bundle.TotalSpace.mk' F (p y₀) (s y₀)) :=
    ((e.continuousOn _ hPoint).continuousAt (e.open_source.mem_nhds hPoint)).snd
  have hChart : ContinuousAt (fun y => (e (Bundle.TotalSpace.mk' F (p y) (s y))).2) y₀ :=
    hCoordAt.comp' (f := fun y : α => Bundle.TotalSpace.mk' F (p y) (s y)) hTotal
  apply hChart.congr_of_eventuallyEq
  filter_upwards [hBase.eventually (e.open_baseSet.mem_nhds hp)] with y hy
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy (s y)

private theorem decoded_jet_continuous [∀ p, NormedSpace ℂ (V p)]
    (n : ℕ) (J : (p : Sphere4) → Coord n →ₗ[ℂ] V p)
    (hJ : Continuous (fun y : Sphere4 × Coord n =>
      Bundle.TotalSpace.mk' F y.1 (J y.1 y.2)))
    (D : (p : Sphere4) → (Fin 5 → V p) →ₗ[ℝ] NativeJet V p)
    (hD : ∀ (p : Sphere4) (z : Fin 5 → V p) (w : NativeTangent p),
      D p z w = ∑ i : Fin 5,
        S4StereographicMetric.roundInner p (projectedDirection p i) w • z i) :
    Continuous (fun y : Sphere4 × Blocks n =>
      Bundle.TotalSpace.mk' (ModelJet F) (E := NativeJet V) y.1
        (D y.1 (fun i : Fin 5 => J y.1 (y.2 i)))) := by
  apply continuous_iff_continuousAt.2
  intro y₀
  let decode (y : Sphere4 × Blocks n) : Bundle.TotalSpace (ModelJet F) (NativeJet V) :=
    Bundle.TotalSpace.mk' (ModelJet F) y.1 (D y.1 (fun i : Fin 5 => J y.1 (y.2 i)))
  change ContinuousAt decode y₀
  apply (continuousAt_hom_bundle (σ := RingHom.id ℝ) (F₁ := Model4) (E₁ := NativeTangent)
    (F₂ := F) (E₂ := V) decode).2
  refine ⟨continuous_fst.continuousAt, ?_⟩
  let eT := trivializationAt Model4 NativeTangent y₀.1
  let eV := trivializationAt F V y₀.1
  change ContinuousAt (fun y : Sphere4 × Blocks n =>
    ContinuousLinearMap.inCoordinates Model4 NativeTangent F V y₀.1 y.1 y₀.1 y.1
      (D y.1 (fun i : Fin 5 => J y.1 (y.2 i)))) y₀
  apply continuousAt_of_model_columns
  intro k
  let b : Model4 := EuclideanSpace.basisFun (Fin 4) ℝ k
  let coeff (i : Fin 5) (y : Sphere4 × Blocks n) :=
    S4StereographicMetric.roundInner y.1 (projectedDirection y.1 i) (eT.symmL ℝ y.1 b)
  let value (i : Fin 5) (y : Sphere4 × Blocks n) :=
    eV.continuousLinearMapAt ℝ y.1 (J y.1 (y.2 i))
  have hCoeff (i : Fin 5) : ContinuousAt (coeff i) y₀ :=
    (tangent_coeff_continuousAt y₀.1 b i).comp continuous_fst.continuousAt
  have hValue (i : Fin 5) : ContinuousAt (value i) y₀ := by
    have hInput : Continuous (fun y : Sphere4 × Blocks n => (y.1, y.2 i)) :=
      continuous_fst.prodMk ((PiLp.continuous_apply 2 (fun _ : Fin 5 => Coord n) i).comp
        continuous_snd)
    exact local_value_coordinate_continuousAt Prod.fst
      (fun y : Sphere4 × Blocks n => J y.1 (y.2 i)) y₀
      continuous_fst.continuousAt (hJ.comp hInput).continuousAt
  have hSum : ContinuousAt (fun y => ∑ i : Fin 5, coeff i y • value i y) y₀ :=
    tendsto_finsetSum Finset.univ (fun i _ => (hCoeff i).smul (hValue i))
  apply hSum.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro y
  change eV.continuousLinearMapAt ℝ y.1
    (D y.1 (fun i : Fin 5 => J y.1 (y.2 i)) (eT.symmL ℝ y.1 b)) = _
  rw [hD, map_sum]
  simp only [map_smul, coeff, value]

end LocalBundle

run_cmd recordBoundary "GENUINE_HOM_DECODER_END"

theorem exists_native_jet_continuous_coordinates :
    ∀ (V : S4StereographicMetric.S4 → Type u) (F : Type v)
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
      [∀ p, NormedSpace ℝ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]
      [TopologicalSpace (Bundle.TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
      (n : ℕ)
      (I : (p : S4StereographicMetric.S4) → V p →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
      (J : (p : S4StereographicMetric.S4) → EuclideanSpace ℂ (Fin n) →ₗ[ℂ] V p),
      Continuous (fun q : Bundle.TotalSpace F V => I q.proj q.snd) →
      Continuous (fun y : S4StereographicMetric.S4 × EuclideanSpace ℂ (Fin n) =>
        Bundle.TotalSpace.mk' F y.1 (J y.1 y.2)) →
      let S4 := S4StereographicMetric.S4;
      let T := fun p : S4 => TangentSpace (𝓡 4) p;
      let H := fun p : S4 => T p →L[ℝ] V p;
      let M := S4StereographicMetric.E4 →L[ℝ] F;
      let B := PiLp 2 (fun _ : Fin 5 => EuclideanSpace ℂ (Fin n));
      let X := fun (p : S4) (i : Fin 5) =>
        S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
      let c := fun (p : S4) (i : Fin 5) =>
        inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ));
      ∃ D : (p : S4) → (Fin 5 → V p) →ₗ[ℝ] H p,
        Continuous (fun q : Bundle.TotalSpace M H =>
          (WithLp.toLp 2 (fun i : Fin 5 => I q.proj (q.snd (X q.proj i))) : B)) ∧
        Continuous (fun y : S4 × B =>
          Bundle.TotalSpace.mk' M (E := H) y.1 (D y.1 (fun i : Fin 5 => J y.1 (y.2 i)))) ∧
        (∀ (p : S4) (y : Fin 5 → V p) (v : T p),
          D p y v = ∑ i : Fin 5, S4StereographicMetric.roundInner p (X p i) v • y i) ∧
        (∀ (p : S4) (L : H p),
          (∑ i : Fin 5, c p i • L (X p i)) = 0 ∧
          D p (fun i : Fin 5 => L (X p i)) = L) ∧
        (∀ (p : S4) (y : Fin 5 → V p) (j : Fin 5),
          D p y (X p j) = y j - c p j • (∑ i : Fin 5, c p i • y i)) ∧
        (∀ (p : S4) (L : H p) (b : Basis (Fin 4) ℝ (T p)),
          (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) =
            if i = j then 1 else 0) →
          ‖(WithLp.toLp 2 (fun i : Fin 5 => I p (L (X p i))) : B)‖ ^ 2 =
            ∑ j : Fin 4, ‖L (b j)‖ ^ 2) := by
  intro V F _ _ _ _ _ _ _ _ _ n I J hI hJ
  classical
  let hExists (p : Sphere4) :=
    (S4RoundJetCoordinates.round_projected_jet_coordinates (V p) p).2.2
  let D (p : Sphere4) : (Fin 5 → V p) →ₗ[ℝ] NativeJet V p :=
    Classical.choose (hExists p)
  have hSpec (p : Sphere4) := Classical.choose_spec (hExists p)
  have hFormula (p : Sphere4) (y : Fin 5 → V p) (w : NativeTangent p) :
      D p y w = ∑ i : Fin 5,
        S4StereographicMetric.roundInner p (projectedDirection p i) w • y i :=
    (hSpec p).1 y w
  refine ⟨D, encoded_jet_continuous (F := F) n I hI,
    decoded_jet_continuous (F := F) n J hJ D hFormula, hFormula,
    (fun p => (hSpec p).2.1), (fun p => (hSpec p).2.2.1), ?_⟩
  intro p L b hb
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.toLp_apply, LinearIsometry.norm_map]
  exact (hSpec p).2.2.2.2 L b hb

run_cmd recordBoundary "INTRINSIC_NATIVE_NORM_AND_EXACT_COORDINATES_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeJetContinuousCoordinates
