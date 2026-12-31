import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open AdjointModelIdentification (modelLinearEquiv modelLinearEquiv_full_value modelMatrix_mem_su2)
open scoped Classical
set_option maxHeartbeats 311000000
set_option maxRecDepth 93000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryAtomHasTheWholeSupportInItsLoopImageOrItsActualTwoFormIsZero

universe u

open KnotHolonomy.Dots.Development.SingularAnalysis

/-- For the diagonal element, the two off-diagonal coordinates have
opposite weights.  We use both coordinates directly, without passing
through an identification of the skew-Hermitian condition. -/
private theorem diagonal_test_forces_zero_off_diagonal
    (M : Matrix2)
    (h : ∀ g : SU2, M * (g : Matrix2) = (g : Matrix2) * M) :
    M 0 1 = 0 ∧ M 1 0 = 0 := by
  let d : Matrix2 := !![Complex.I, 0; 0, -Complex.I]
  have hd : d ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine Matrix.mem_specialUnitaryGroup_iff.mpr
      ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext a b
      fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
        norm_num [d, Matrix.star_eq_conjTranspose,
          Matrix.mul_apply, Fin.sum_univ_two,
          Complex.mul_re, Complex.mul_im]
    · apply Complex.ext <;>
        norm_num [d, Matrix.det_fin_two,
          Complex.mul_re, Complex.mul_im]
  have heq : M * d = d * M := h ⟨d, hd⟩
  have h01 : M 0 1 * (-Complex.I) = Complex.I * M 0 1 := by
    have hc := congrArg (fun A : Matrix2 => A 0 1) heq
    simpa [Matrix.mul_apply, Fin.sum_univ_two, d] using hc
  have h10 : M 1 0 * Complex.I = (-Complex.I) * M 1 0 := by
    have hc := congrArg (fun A : Matrix2 => A 1 0) heq
    simpa [Matrix.mul_apply, Fin.sum_univ_two, d] using hc
  have hn : (2 : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by norm_num) Complex.I_ne_zero
  constructor
  · have hprod : (2 * Complex.I) * M 0 1 = 0 := by
      calc
        (2 * Complex.I) * M 0 1 =
            Complex.I * M 0 1 - M 0 1 * (-Complex.I) := by ring
        _ = 0 := sub_eq_zero.mpr h01.symm
    exact (mul_eq_zero.mp hprod).resolve_left hn
  · have hprod : (2 * Complex.I) * M 1 0 = 0 := by
      calc
        (2 * Complex.I) * M 1 0 =
            M 1 0 * Complex.I - (-Complex.I) * M 1 0 := by ring
        _ = 0 := sub_eq_zero.mpr h10
    exact (mul_eq_zero.mp hprod).resolve_left hn

/-- The upper right coordinate of the real quarter turn detects the
difference of the diagonal entries.  Trace zero then removes their
common scalar part. -/
private theorem quarter_turn_and_trace_force_zero_diagonal
    (M : Matrix2)
    (h : ∀ g : SU2, M * (g : Matrix2) = (g : Matrix2) * M)
    (ht : Matrix.trace M = 0) :
    M 0 0 = 0 ∧ M 1 1 = 0 := by
  let j : Matrix2 := !![0, 1; -1, 0]
  have hj : j ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine Matrix.mem_specialUnitaryGroup_iff.mpr
      ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext a b
      fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
        norm_num [j, Matrix.star_eq_conjTranspose,
          Matrix.mul_apply, Fin.sum_univ_two,
          Complex.mul_re, Complex.mul_im]
    · apply Complex.ext <;>
        norm_num [j, Matrix.det_fin_two,
          Complex.mul_re, Complex.mul_im]
  have heq : M * j = j * M := h ⟨j, hj⟩
  have hdiag : M 0 0 = M 1 1 := by
    have hc := congrArg (fun A : Matrix2 => A 0 1) heq
    simpa [Matrix.mul_apply, Fin.sum_univ_two, j] using hc
  have hsum : M 0 0 + M 1 1 = 0 := by
    simpa only [Matrix.trace_fin_two] using ht
  have htwice : (2 : ℂ) * M 1 1 = 0 := by
    rw [two_mul]
    exact hdiag ▸ hsum
  have hz : M 1 1 = 0 :=
    (mul_eq_zero.mp htwice).resolve_left (by norm_num)
  exact ⟨hdiag.trans hz, hz⟩

/-- Recover zero in the adjoint model itself. The two matrix tests
act on the actual image of the model, with its own trace condition. -/
private theorem fixed_adjoint_model_is_zero
    (x : ASDAdjoint.AdjointModel)
    (h : ∀ g : SU2, ASDAdjoint.modelMatrix x * (g : Matrix2) =
      (g : Matrix2) * ASDAdjoint.modelMatrix x) :
    x = 0 := by
  let M := ASDAdjoint.modelMatrix x
  have hM : M ∈ su2 := modelMatrix_mem_su2 x
  have ht : Matrix.trace M = 0 :=
    ((mem_su2 M).mp hM).2
  obtain ⟨h01, h10⟩ := diagonal_test_forces_zero_off_diagonal M h
  obtain ⟨h00, h11⟩ := quarter_turn_and_trace_force_zero_diagonal M h ht
  have hm : M = 0 := by
    apply Matrix.ext
    intro i k
    fin_cases i <;> fin_cases k
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  apply modelLinearEquiv.injective
  rw [map_zero]
  apply SU2HilbertTrace.toActual.injective
  apply Subtype.val_injective
  change SU2HilbertTrace.toMatrix (modelLinearEquiv x) =
    SU2HilbertTrace.toMatrix 0
  rw [modelLinearEquiv_full_value, map_zero]
  exact hm

/-- At arity zero each conjugated tuple agrees with the original
tuple by elimination of its index. Equivariance therefore fixes the
same value under every conjugation. -/
private theorem empty_tuple_atom_value
    {Knot : Representative} {disk : ImmersedDisk Knot}
    {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (hzero : X.arity = 0) :
    ∀ v : Fin X.arity → SU2, X.Φ v = 0 := by
  intro v
  apply fixed_adjoint_model_is_zero
  intro g
  have htuple : (fun i => g * v i * g⁻¹) = v := by
    funext i
    have hi : i.val < X.arity := i.isLt
    exact (Nat.not_lt_zero i.val (lt_of_lt_of_eq hi hzero)).elim
  have hfix := X.equivariantΦ g v
  rw [htuple] at hfix
  have hinv : ((g⁻¹ : SU2) : Matrix2) * (g : Matrix2) = 1 :=
    congrArg (fun a : SU2 => (a : Matrix2)) (inv_mul_cancel g)
  let M := ASDAdjoint.modelMatrix (X.Φ v)
  calc
    M * (g : Matrix2) =
        ((g : Matrix2) * M * ((g⁻¹ : SU2) : Matrix2)) * (g : Matrix2) :=
      congrArg (fun A : Matrix2 => A * (g : Matrix2)) hfix
    _ = ((g : Matrix2) * M) * (((g⁻¹ : SU2) : Matrix2) * (g : Matrix2)) :=
      mul_assoc _ _ _
    _ = (g : Matrix2) * M := by rw [hinv, mul_one]

/-- Keep the cutoffs and holonomies selected by this particular read.
Every transported value vanishes, so the alternating map is pointwise
zero at every base point, including points outside the cutoff region. -/
private theorem zero_values_give_zero_physical_read
    {Knot : Representative} {disk : ImmersedDisk Knot}
    {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S)
    (hzero : ∀ v : Fin X.arity → SU2, X.Φ v = 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (T : ASDClosedGraph.TwoForm S.bundle),
      fixedPhysicalAtomRead S X A T → T = 0 := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro A T hread
  obtain ⟨χ, ψ, hLie, hA, _, _, _, _, hT⟩ := hread
  let c := extChartAt (𝓡 4) X.baseChart
  let H := fun (q : OriginalNativeCompactInteriorHolonomyEnergy.P S) i =>
    curveHolonomy (𝓡 4)
      (plateauMatrix S.bundle X.frameChart χ ψ A) hLie hA
      (fun t => X.Q i (c q,t)) (X.smoothSlices i (c q))
  let U := fun q => normalizedActualAdjointFrame S.bundle X.frameChart q
  have hsection (q : OriginalNativeCompactInteriorHolonomyEnergy.P S) :
      (U q).symm (X.Φ (H q)) = 0 := by
    rw [hzero (H q), map_zero]
  have hbody : T =
      localBodyAtom S X.ζ X.η (fun q => (U q).symm (X.Φ (H q))) :=
    hT
  rw [hbody]
  funext q
  apply ContinuousAlternatingMap.ext
  intro v
  change (X.ζ q • (X.η q).smulRight ((U q).symm (X.Φ (H q)))) v = 0
  rw [ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smulRight_apply, hsection q, smul_zero, smul_zero]

theorem the_actual_equivariant_atom_either_has_all_its_base_points_on_the_loop_image_or_has_identically_zero_readings :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (Z : Atom S),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (0 < Z.arity ∧ tsupport Z.ζ ⊆ originalWholeLoopImage S Z) ∨
      (Z.arity = 0 ∧ originalWholeLoopImage S Z = ∅ ∧
        (∀ v : Fin Z.arity → SU2, Z.Φ v = 0) ∧
        ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
          (T : ASDClosedGraph.TwoForm S.bundle), fixedPhysicalAtomRead S Z A T → T = 0) := by
  intro Knot disk ν omega S Z
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  by_cases hzero : Z.arity = 0
  · have hempty : originalWholeLoopImage S Z = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro q hq
      unfold originalWholeLoopImage at hq
      obtain ⟨i, _⟩ := Set.mem_iUnion.mp hq
      have hlt : i.val < Z.arity := i.isLt
      exact Nat.not_lt_zero i.val (lt_of_lt_of_eq hlt hzero)
    have hvalues : ∀ v : Fin Z.arity → SU2, Z.Φ v = 0 :=
      empty_tuple_atom_value S Z hzero
    have hreads :
        ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
          (T : ASDClosedGraph.TwoForm S.bundle),
          fixedPhysicalAtomRead S Z A T → T = 0 :=
      zero_values_give_zero_physical_read S Z hvalues
    exact Or.inr ⟨hzero, hempty, hvalues, hreads⟩
  · have hpos : 0 < Z.arity := Nat.pos_of_ne_zero hzero
    let i : Fin Z.arity := ⟨0, hpos⟩
    let c := extChartAt (𝓡 4) Z.baseChart
    have htime : (0 : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_rfl, zero_le_one⟩
    have hsupport : tsupport Z.ζ ⊆ originalWholeLoopImage S Z := by
      intro q hq
      have hstart : Z.Q i (c q, 0) = q :=
        (Z.commonBase q hq i).1
      have hpair : (q, (0 : ℝ)) ∈ tsupport Z.ζ ×ˢ Icc (0 : ℝ) 1 :=
        ⟨hq, htime⟩
      have himage : q ∈
          (fun p : OriginalNativeCompactInteriorHolonomyEnergy.P S × ℝ =>
            Z.Q i (c p.1, p.2)) '' (tsupport Z.ζ ×ˢ Icc (0 : ℝ) 1) :=
        ⟨(q, 0), hpair, hstart⟩
      unfold originalWholeLoopImage
      exact Set.mem_iUnion.mpr ⟨i, himage⟩
    exact Or.inl ⟨hpos, hsupport⟩

end KnotHolonomy.ProofExecution20261113.OriginalEveryAtomHasTheWholeSupportInItsLoopImageOrItsActualTwoFormIsZero
