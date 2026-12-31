import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
set_option maxHeartbeats 57000000
set_option synthInstance.maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedFiberProductsReadAllMatrixRecursionsOnTheSameOpenCore

universe u

/-- Construct the family before choosing a point or a frame. The third
equation records the opposite order needed on the inverse total space. -/
private theorem ordered_products :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let P := ASDGeometry.Complement G
    ∀ (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
      ∃ f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
        (∀ p, f 0 p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
        (∀ n p, f (n+1) p = (g n p).trans (f n p)) ∧
        (∀ n p v, (f (n+1) p).symm v = (g n p).symm ((f n p).symm v)) := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E P g
  let Family := ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p
  let start : Family := fun p => ContinuousLinearEquiv.refl ℂ (E.Fiber p)
  let step : ℕ → Family → Family :=
    fun n previous p => (g n p).trans (previous p)
  let f : ℕ → Family :=
    Nat.rec (motive := fun _ => Family) start step
  have hzero (p : P) : f 0 p = ContinuousLinearEquiv.refl ℂ (E.Fiber p) := by
    rfl
  have hstep (n : ℕ) (p : P) :
      f (n+1) p = (g n p).trans (f n p) := by
    rfl
  refine ⟨f, hzero, hstep, ?_⟩
  intro n p v
  exact congrArg (fun a : E.Fiber p ≃L[ℂ] E.Fiber p => a.symm v)
    (hstep n p)

/-- Both original forms are preserved on the whole base, even where
continuity of the actions is not assumed. -/
private theorem products_preserve_forms :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let P := ASDGeometry.Complement G
    ∀ (g f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
      (∀ p v, f 0 p v = v) →
      (∀ n p v, f (n+1) p v = f n p (g n p v)) →
      (∀ n p v w, E.Hermitian p (g n p v) (g n p w) = E.Hermitian p v w) →
      (∀ n p v w, E.Determinant p (g n p v) (g n p w) = E.Determinant p v w) →
      ∀ n p,
        (∀ v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) ∧
        (∀ v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E P g f hzero hstep hH hD n p
  induction n with
  | zero =>
    constructor
    · intro v w
      rw [hzero p v, hzero p w]
    · intro v w
      rw [hzero p v, hzero p w]
  | succ n ih =>
    constructor
    · intro v w
      calc
        E.Hermitian p (f (n+1) p v) (f (n+1) p w) =
            E.Hermitian p (f n p (g n p v)) (f n p (g n p w)) := by
              rw [hstep n p v, hstep n p w]
        _ = E.Hermitian p (g n p v) (g n p w) :=
          ih.1 (g n p v) (g n p w)
        _ = E.Hermitian p v w := hH n p v w
    · intro v w
      calc
        E.Determinant p (f (n+1) p v) (f (n+1) p w) =
            E.Determinant p (f n p (g n p v)) (f n p (g n p w)) := by
              rw [hstep n p v, hstep n p w]
        _ = E.Determinant p (g n p v) (g n p w) :=
          ih.2 (g n p v) (g n p w)
        _ = E.Determinant p v w := hD n p v w

/-- The lifts preserve the inverse image of any subset of the base.
Thus each composition can use the same domain on both sides. -/
private theorem products_continuous_in_both_directions :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let P := ASDGeometry.Complement G
    let X := ASDWeightedGauge.OriginalTotal E
    let forward := fun (a : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) =>
      fun z : X => (⟨z.proj, a z.proj z.snd⟩ : X)
    let backward := fun (a : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) =>
      fun z : X => (⟨z.proj, (a z.proj).symm z.snd⟩ : X)
    ∀ (U : Set P) (g f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
      let Z := (fun z : X => z.proj) ⁻¹' U
      (∀ p, f 0 p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) →
      (∀ n p v, f (n+1) p v = f n p (g n p v)) →
      (∀ n p v, (f (n+1) p).symm v = (g n p).symm ((f n p).symm v)) →
      (∀ n, ContinuousOn (forward (g n)) Z) →
      (∀ n, ContinuousOn (backward (g n)) Z) →
      ∀ n, ContinuousOn (forward (f n)) Z ∧ ContinuousOn (backward (f n)) Z := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E P X forward backward U g f Z hzero hstep hinv hg hgInv
  have forward_maps (n : ℕ) : MapsTo (forward (g n)) Z Z := by
    intro z hz
    change z.proj ∈ U
    exact hz
  have backward_maps (n : ℕ) : MapsTo (backward (f n)) Z Z := by
    intro z hz
    change z.proj ∈ U
    exact hz
  have forward_zero : forward (f 0) = id := by
    funext z
    change (⟨z.proj, f 0 z.proj z.snd⟩ : X) = z
    rw [hzero z.proj] <;> rfl
  have backward_zero : backward (f 0) = id := by
    funext z
    change (⟨z.proj, (f 0 z.proj).symm z.snd⟩ : X) = z
    rw [hzero z.proj] <;> rfl
  have forward_step (n : ℕ) :
      forward (f (n+1)) = forward (f n) ∘ forward (g n) := by
    funext z
    exact congrArg (fun v : E.Fiber z.proj => (⟨z.proj, v⟩ : X))
      (hstep n z.proj z.snd)
  have backward_step (n : ℕ) :
      backward (f (n+1)) = backward (g n) ∘ backward (f n) := by
    funext z
    exact congrArg (fun v : E.Fiber z.proj => (⟨z.proj, v⟩ : X))
      (hinv n z.proj z.snd)
  intro n
  induction n with
  | zero =>
    rw [forward_zero, backward_zero]
    exact ⟨continuous_id.continuousOn, continuous_id.continuousOn⟩
  | succ n ih =>
    rw [forward_step n, backward_step n]
    constructor
    · exact ih.1.comp (hg n) (forward_maps n)
    · exact (hgInv n).comp ih.2 (backward_maps n)

/-- At a fixed point the inductive hypothesis is needed on the vector
already acted on by the newest factor. -/
private theorem recursion_in_frame
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (g f : ℕ → W ≃L[ℂ] W)
    (hzero : ∀ v, f 0 v = v)
    (hstep : ∀ n v, f (n+1) v = f n (g n v))
    (A : W ≃ₗᵢ[ℂ] SU2Model)
    (Y Q : ℕ → Matrix2) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    Q 0 = 1 →
    (∀ n, Q (n+1) = Q n * Y n) →
    (∀ n v, op (Y n) (A v) = A (g n v)) →
    ∀ n v, op (Q n) (A v) = A (f n v) := by
  intro op hQzero hQstep hY n
  induction n with
  | zero =>
    intro v
    calc
      op (Q 0) (A v) = op 1 (A v) := by
        rw [hQzero]
      _ = (1 : SU2Model →L[ℂ] SU2Model) (A v) := by
        rw [map_one op]
      _ = A v := by rfl
      _ = A (f 0 v) := congrArg A (hzero v).symm
  | succ n ih =>
    intro v
    calc
      op (Q (n+1)) (A v) = op (Q n * Y n) (A v) := by
        rw [hQstep n]
      _ = (op (Q n) * op (Y n)) (A v) := by
        rw [map_mul op]
      _ = op (Q n) (op (Y n) (A v)) := by
        rfl
      _ = op (Q n) (A (g n v)) :=
        congrArg (fun x => op (Q n) x) (hY n v)
      _ = A (f n (g n v)) := ih (g n v)
      _ = A (f (n+1) v) := congrArg A (hstep n v).symm

theorem one_ordered_sequence_of_continuous_fiber_actions_agrees_with_every_compatible_recursion_of_matrix_values :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let P := ASDGeometry.Complement G
    let X := ASDWeightedGauge.OriginalTotal E
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Good := fun (U : Set P) (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) =>
      let Z := (fun z : X => z.proj) ⁻¹' U
      (∀ p v w, E.Hermitian p (g p v) (g p w) = E.Hermitian p v w) ∧
      (∀ p v w, E.Determinant p (g p v) (g p w) = E.Determinant p v w) ∧
      ContinuousOn (fun z : X => (⟨z.proj,g z.proj z.snd⟩ : X)) Z ∧
      ContinuousOn (fun z : X => (⟨z.proj,(g z.proj).symm z.snd⟩ : X)) Z
    ∀ (U : Set P) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
      (∀ n, Good U (g n)) →
      ∃ f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
        (∀ p v, f 0 p v = v) ∧ (∀ n p v, f (n+1) p v = f n p (g n p v)) ∧
        (∀ n, Good U (f n)) ∧
        ∀ (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (Y Q : ℕ → Matrix2),
          Q 0 = 1 → (∀ n, Q (n+1) = Q n * Y n) →
          (∀ n v, op (Y n) (A v) = A (g n p v)) →
          ∀ n v, op (Q n) (A v) = A (f n p v) := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E P X op Good U g hg
  obtain ⟨f, hzero, htrans, hinv⟩ := ordered_products S g
  have initial (p : P) (v : E.Fiber p) : f 0 p v = v := by
    exact congrArg (fun a : E.Fiber p ≃L[ℂ] E.Fiber p => a v) (hzero p)
  have advance (n : ℕ) (p : P) (v : E.Fiber p) :
      f (n+1) p v = f n p (g n p v) := by
    exact congrArg (fun a : E.Fiber p ≃L[ℂ] E.Fiber p => a v) (htrans n p)
  have forms := products_preserve_forms S g f initial advance
    (fun n => (hg n).1)
    (fun n => (hg n).2.1)
  have lifts := products_continuous_in_both_directions S U g f hzero advance hinv
    (fun n => (hg n).2.2.1)
    (fun n => (hg n).2.2.2)
  refine ⟨f, initial, advance, ?_, ?_⟩
  · intro n
    exact ⟨fun p => (forms n p).1,
      fun p => (forms n p).2,
      (lifts n).1,
      (lifts n).2⟩
  · intro p A Y Q hQzero hQstep hY
    exact recursion_in_frame
      (fun n => g n p)
      (fun n => f n p)
      (initial p)
      (fun n => advance n p)
      A Y Q hQzero hQstep hY

end KnotHolonomy.ProofExecution20261113.OriginalOrderedFiberProductsReadAllMatrixRecursionsOnTheSameOpenCore
