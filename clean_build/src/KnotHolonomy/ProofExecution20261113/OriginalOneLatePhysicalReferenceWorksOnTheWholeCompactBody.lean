import KnotHolonomy.ProofExecution20261113.OriginalHermitianAndDeterminantForceEveryContinuousLiftToBeSpecialUnitary
import KnotHolonomy.ProofExecution20261113.OriginalTheAlignedWindowReadsTheSamePhysicalFiberMap
import KnotHolonomy.ProofExecution20261113.OriginalEveryEventualPhysicalLiftIsLocalAndSurvivesTheSameSubsequence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 195000
set_option maxHeartbeats 1950000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Filter MeasureTheory Function Bundle Manifold
open scoped _root_.Topology EuclideanSpace Manifold BigOperators ContDiff InnerProductSpace Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open scoped Bundle ENNReal NNReal
open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

open private linearRows from
  KnotHolonomy.ProofExecution20261113.OriginalAStrongLeftAlignmentPreservesEveryLocalConnectionRow
open OriginalHermitianAndDeterminantForceEveryContinuousLiftToBeSpecialUnitary
open OriginalTheAlignedWindowReadsTheSamePhysicalFiberMap
open OriginalEveryEventualPhysicalLiftIsLocalAndSurvivesTheSameSubsequence

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLatePhysicalReferenceWorksOnTheWholeCompactBody

universe u

private theorem uniform_local_threshold {T : Type u} [TopologicalSpace T]
    (K : Set T) (hK : IsCompact K) (L : ℕ → T → Prop)
    (hloc : ∀ p ∈ K, ∃ D : Set T, IsOpen D ∧ p ∈ D ∧
      ∃ N : ℕ, ∀ m ≥ N, ∀ q ∈ D, L m q) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ p ∈ K, ∃ D : Set T, IsOpen D ∧ p ∈ D ∧ ∀ q ∈ D, L m q := by
  let Good := fun m p => ∃ D : Set T, IsOpen D ∧ p ∈ D ∧ ∀ q ∈ D, L m q
  have h : ∀ p ∈ K, ∀ᶠ z : ℕ × T in atTop ×ˢ 𝓝 p, Good z.1 z.2 := by
    intro p hp
    obtain ⟨D, hD, hpD, N, hN⟩ := hloc p hp
    have hd : ∀ᶠ q in 𝓝 p, q ∈ D := hD.mem_nhds hpD
    exact ((eventually_ge_atTop N).prod_mk hd).mono fun z hz =>
      ⟨D, hD, hz.2, hN z.1 hz.1⟩
  simp only [← eventually_iSup, ← hK.prod_nhdsSet_eq_biSup] at h
  have hall : ∀ᶠ m in atTop, ∀ p ∈ K, Good m p :=
    h.curry.mono fun _ hm => hm.self_of_nhdsSet
  exact eventually_atTop.1 hall

private theorem fixed_inverse_rows (O : Set (Model 4))
    (hsub : O ⊆ Metric.ball (0 : Model 4) 1) (Y : Model 4 → Matrix2)
    (hy : ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y))
    (hu : ∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    let A := fun (_ : ℕ) z => star (Y z)
    (∀ z ∈ O, StrongWithRowsAt 3 z A) ∧
    (∀ n, ∀ z ∈ O, A n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  intro A
  constructor
  · intro z hz
    exact linearRows (hsub hz)
      (starL' ℝ : Matrix2 ≃L[ℝ] Matrix2).toContinuousLinearMap (hy z hz)
  · intro n z hz
    let U : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨Y z, hu z hz⟩
    exact (star U).property

private theorem inverse_in_each_frame
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (F : W ≃ₗᵢ[ℂ] SU2Model) (g : W ≃L[ℂ] W) (A : Matrix2)
    (ha : A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ s, op A (F s) = F (g s)) →
    ∀ s, op (star A) (F s) = F (g.symm s) := by
  intro op hread s
  have hunit := (Matrix.mem_specialUnitaryGroup_iff.mp ha).1
  have hleft : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hunit
  have hs : op A (F (g.symm s)) = F s := by
    rw [hread, g.apply_symm_apply]
  calc
    op (star A) (F s) = op (star A) (op A (F (g.symm s))) :=
      congrArg (op (star A)) hs.symm
    _ = op (star A * A) (F (g.symm s)) := by
      rw [map_mul]
      rfl
    _ = F (g.symm s) := by
      rw [hleft, map_one]
      rfl

private theorem preserve_pair {W : Type u} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {Z : Type} (B : W → W → Z) (a b : W ≃L[ℂ] W)
    (ha : ∀ v w, B (a v) (a w) = B v w)
    (hb : ∀ v w, B (b v) (b w) = B v w) (v w : W) :
    B ((b.trans a.symm) v) ((b.trans a.symm) w) = B v w := by
  have h := ha (a.symm (b v)) (a.symm (b w))
  rw [a.apply_symm_apply, a.apply_symm_apply] at h
  exact h.symm.trans (hb v w)

theorem one_late_physical_reference_works_on_the_whole_compact_body :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    letI : MeasurableSpace P := borel _
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    ∀ (x : ℕ → S.Configuration),
    let basis₄ := S4StereographicMetric.basis
    let Lift := fun (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (p₀ : M) =>
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (Uloc : Set M) (O : Set X) (Nloc : ℕ),
        let b₀ := ctr i
        let W := Metric.ball b₀ R
        let seq := fun n : ℕ => Nloc + n
        p₀ ∈ Uloc ∧ IsOpen Uloc ∧ IsCompact (closure Uloc) ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ Uloc →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
        ∃ (Y : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
          (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
            f n j z = t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • Aloc (Φ (seq n)) l (α z)) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
          (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) ∧
          (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (basis₄ j) + c j n z * Y n z =
            Y n z * matrixRead (f n j z)) ∧
          (∀ᵐ z ∂(volume : Measure X).restrict O,
            ∃ p : P, proj i (α z) = p.val ∧ ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) ∧
          (∀ n, ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
            ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
              ∀ s, op (Y n z) (F s) = F (g (seq n) p s))
    ∀ (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
    (∀ n p v w, E.Hermitian p (g n p v) (g n p w) = E.Hermitian p v w) →
    (∀ n p v w, E.Determinant p (g n p v) (g n p w) = E.Determinant p v w) →
    ∀ K : Set M, IsCompact K → (∀ p ∈ K, Lift Φ g p) →
    let gR := fun (m n : ℕ) (p : P) => (g (m + n) p).trans (g m p).symm
    let ΦR := fun (m n : ℕ) => Φ (m + n)
    ∃ N : ℕ, ∀ m ≥ N,
      (∀ n p v w, E.Hermitian p (gR m n p v) (gR m n p w) = E.Hermitian p v w) ∧
      (∀ n p v w, E.Determinant p (gR m n p v) (gR m n p w) = E.Determinant p v w) ∧
      (∀ p, gR m 0 p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
      (∀ p₀ ∈ K, ∃ D : Set M, IsOpen D ∧ p₀ ∈ D ∧ ∀ p ∈ D, Lift (ΦR m) (gR m) p) ∧
      ∀ τ : ℕ → ℕ, Tendsto τ atTop atTop →
      ∀ g' : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
      ∀ p₀ ∈ K, ∀ D : Set M, IsOpen D → p₀ ∈ D →
        (∀ᶠ n in atTop, ∀ p : P, p.val ∈ D → g' n p = gR m (τ n) p) →
        Lift (ΦR m ∘ τ) g' p₀ := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P X V I C χ op Tr obs Frame
  let _ : MeasurableSpace P := borel _
  intro ctr M proj valid₀ x basis₄ Lift
    Φ g hH hDet K hK hLift gR ΦR
  have local_supply : ∀ p₀ ∈ K, ∃ D : Set M, IsOpen D ∧ p₀ ∈ D ∧
      ∃ N : ℕ, ∀ m ≥ N, ∀ q ∈ D, Lift (ΦR m) (gR m) q := by
    intro p₀ hp₀
    obtain ⟨i, R, A, L₀, t, α, U, O, N, hp, hU, hcl, hrows, hcomp,
      hO, hsmall, ht, hα, hball, Y, c, f, hf, hY, hc, heq, hfr, hread⟩ := hLift p₀ hp₀
    refine ⟨U, hU, hp, N, ?_⟩
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hone : O ⊆ Metric.ball (0 : X) 1 :=
      hsmall.trans (Metric.ball_subset_ball (by norm_num))
    have hcont : ∀ z ∈ O, ContDiffAt ℝ 1 (Y d) z := by
      intro z hz
      obtain ⟨D, hD, hzD, hcd⟩ := (hY d z hz).1
      exact (hcd 0).contDiffAt (hD.mem_nhds hzD)
    have hactual : ∀ᵐ z ∂(volume : Measure X).restrict O,
        ∃ p : P, ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
          ∀ s, op (Y d z) (F s) = F (g (N + d) p s) := by
      filter_upwards [hfr, ae_restrict_mem hO.measurableSet] with z h hz
      obtain ⟨p, hpz, F, hF⟩ := h
      exact ⟨p, F, hread d z hz p hpz F hF⟩
    have hsu : ∀ z ∈ O, Y d z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      ((hermitian_and_determinant_force_every_continuous_lift_to_be_special_unitary
        S g hH hDet).2 O hO (N + d) (Y d) hcont hactual).1
    let B := fun (_ : ℕ) z => star (Y d z)
    obtain ⟨hB, hBsu⟩ := fixed_inverse_rows O hone (Y d) (hY d) hsu
    let r := fun n : ℕ => d + n
    have hr : Tendsto r atTop atTop := by
      refine tendsto_atTop.2 fun k => ?_
      exact eventually_atTop.2 ⟨k, fun n hn => hn.trans (Nat.le_add_left n d)⟩
    have hseq (n : ℕ) : N + r n = (N + d) + (0 + n) := by
      simp only [r, Nat.zero_add, Nat.add_assoc]
    let Y' := Y ∘ r
    let c' := fun j => c j ∘ r
    let f' := fun j n z => matrixRead (f (r n) j z)
    obtain ⟨hmul, hcoeff, hrow, _, _, hact, _⟩ :=
      the_aligned_window_reads_the_same_physical_fiber_map.{u} 3 O hO hone B Y' c' f'
        hB hBsu
        (fun n z hz => hY (r n) z hz)
        (fun z hz j => reindexRead (hc z hz j) r (Or.inr hr))
        (fun n z hz => heq (r n) z hz)
    intro q hq
    refine ⟨i, R, A, L₀, t, α, U, O, 0, hq, hU, hcl,
      hrows, hcomp, hO, hsmall, ht, hα, hball,
      (fun n z => B n z * Y' n z),
      (fun j n z => (B n z * c' j n z - fderiv ℝ (B n) z (basis₄ j)) * star (B n z)),
      f ∘ r, ?_, hmul, hcoeff, hrow, hfr, ?_⟩
    · intro n
      filter_upwards [hf (r n)] with z hz
      intro j
      exact (hz j).trans (congrArg
        (fun k => t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • A (Φ k) l (α z)) (hseq n))
    · intro n z hz p hpz F hF
      refine hact (E.Fiber p) F n z (g ((N + d) + (0 + n)) p)
        (gR (N + d) (0 + n) p) ?_ ?_
      · intro s
        exact (hread (r n) z hz p hpz F hF s).trans
          (congrArg (fun k => F (g k p s)) (hseq n))
      · intro s
        exact inverse_in_each_frame F (g (N + d) p) (Y d z) (hsu z hz)
          (hread d z hz p hpz F hF) (g ((N + d) + (0 + n)) p s)
  obtain ⟨N, hN⟩ := uniform_local_threshold K hK
    (fun m p => Lift (ΦR m) (gR m) p) local_supply
  refine ⟨N, ?_⟩
  intro m hm
  refine ⟨?_, ?_, ?_, hN m hm, ?_⟩
  · intro n p v w
    exact preserve_pair (fun a b => E.Hermitian p a b) (g m p) (g (m + n) p)
      (hH m p) (hH (m + n) p) v w
  · intro n p v w
    exact preserve_pair (fun a b => E.Determinant p a b) (g m p) (g (m + n) p)
      (hDet m p) (hDet (m + n) p) v w
  · intro p
    apply ContinuousLinearEquiv.ext
    funext v
    exact (g m p).symm_apply_apply v
  · intro τ hτ g' p₀ hp₀ D hD hpD hagree
    obtain ⟨U, _, hpU, hlocal⟩ := hN m hm p₀ hp₀
    exact every_eventual_physical_lift_is_local_and_survives_the_same_subsequence
      S x (ΦR m) (gR m) p₀ (hlocal p₀ hpU) τ hτ D hD hpD g' hagree

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    letI : MeasurableSpace P := borel _
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    ∀ (x : ℕ → S.Configuration),
    let basis₄ := S4StereographicMetric.basis
    let Lift := fun (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (p₀ : M) =>
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (Uloc : Set M) (O : Set X) (Nloc : ℕ),
        let b₀ := ctr i
        let W := Metric.ball b₀ R
        let seq := fun n : ℕ => Nloc + n
        p₀ ∈ Uloc ∧ IsOpen Uloc ∧ IsCompact (closure Uloc) ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ Uloc →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
        ∃ (Y : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
          (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
            f n j z = t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • Aloc (Φ (seq n)) l (α z)) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
          (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) ∧
          (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (basis₄ j) + c j n z * Y n z =
            Y n z * matrixRead (f n j z)) ∧
          (∀ᵐ z ∂(volume : Measure X).restrict O,
            ∃ p : P, proj i (α z) = p.val ∧ ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) ∧
          (∀ n, ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
            ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
              ∀ s, op (Y n z) (F s) = F (g (seq n) p s))
    ∀ (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
    (∀ n p v w, E.Hermitian p (g n p v) (g n p w) = E.Hermitian p v w) →
    (∀ n p v w, E.Determinant p (g n p v) (g n p w) = E.Determinant p v w) →
    ∀ K : Set M, IsCompact K → (∀ p ∈ K, Lift Φ g p) →
    let gR := fun (m n : ℕ) (p : P) => (g (m + n) p).trans (g m p).symm
    let ΦR := fun (m n : ℕ) => Φ (m + n)
    ∃ N : ℕ, ∀ m ≥ N,
      (∀ n p v w, E.Hermitian p (gR m n p v) (gR m n p w) = E.Hermitian p v w) ∧
      (∀ n p v w, E.Determinant p (gR m n p v) (gR m n p w) = E.Determinant p v w) ∧
      (∀ p, gR m 0 p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
      (∀ p₀ ∈ K, ∃ D : Set M, IsOpen D ∧ p₀ ∈ D ∧ ∀ p ∈ D, Lift (ΦR m) (gR m) p) ∧
      ∀ τ : ℕ → ℕ, Tendsto τ atTop atTop →
      ∀ g' : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
      ∀ p₀ ∈ K, ∀ D : Set M, IsOpen D → p₀ ∈ D →
        (∀ᶠ n in atTop, ∀ p : P, p.val ∈ D → g' n p = gR m (τ n) p) →
        Lift (ΦR m ∘ τ) g' p₀ := one_late_physical_reference_works_on_the_whole_compact_body.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneLatePhysicalReferenceWorksOnTheWholeCompactBody
