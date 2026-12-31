import KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise unitInterval BigOperators
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

open private actualDoubleChronologicalTransport actualDoubleChronologicalTransport_init
  actualDoubleChronologicalTransport_deriv actualDoubleChronologicalTransport_unitary
  actualNativeShiftedTransport_reads_double actualNativeSU2_inverse_is_star
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885

namespace KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcDoubledMatrixSupport

run_cmd do
  IO.eprintln "B2900_ARC_A2_PHASE MATRIX_ENTER"

def shiftedDoubled (B : ℝ → Matrix2) (hB : Continuous B) (hSu : ∀ t, B t ∈ su2)
    (δ : ℝ) : ℝ → Matrix2 :=
  actualDoubleChronologicalTransport (fun s => B (s-δ)) (hB.comp (continuous_id.sub continuous_const))
    (fun s => hSu (s-δ))

/-- Signed time is obtained from an actual positive-time launch at -δ.
Every later use separately records the domain on which this expression is valid. -/
def physicalSeamTransport (B : ℝ → Matrix2) (hB : Continuous B) (hSu : ∀ t, B t ∈ su2)
    (δ t : ℝ) : Matrix2 :=
  shiftedDoubled B hB hSu δ (δ+t) * (shiftedDoubled B hB hSu δ δ)ᴴ

theorem actual_shift_back_path (B : ℝ → Matrix2) (hB : Continuous B)
    (hSu : ∀ t, B t ∈ su2) (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) 1)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    physicalSeamTransport B hB hSu δ s =
      nonflatMatrixTransport (actualShiftedNativeMatrixPath B hB 0)
        (actualShiftedNativeMatrixPath_mem B hB hSu 0) s := by
  let C : ℝ → Matrix2 := fun u => B (u-δ)
  have hC : Continuous C := hB.comp (continuous_id.sub continuous_const)
  have hSC : ∀ u, C u ∈ su2 := fun u => hSu (u-δ)
  have pEq : actualShiftedNativeMatrixPath C hC δ = actualShiftedNativeMatrixPath B hB 0 := by
    apply ContinuousMap.ext
    intro x
    change B (δ+(x:ℝ)-δ) = B (0+(x:ℝ))
    congr 1
    ring
  let P := {b : MatrixTimePath // ∀ x, b x ∈ su2}
  have pEq' : (⟨_, actualShiftedNativeMatrixPath_mem C hC hSC δ⟩ : P) =
      ⟨_, actualShiftedNativeMatrixPath_mem B hB hSu 0⟩ := Subtype.ext pEq
  have hPath := congrArg (fun p : P => nonflatMatrixTransport p.val p.property s) pEq'
  exact (actualNativeShiftedTransport_reads_double hC hSC hδ hs).symm.trans hPath

run_cmd do
  IO.eprintln "B2900_ARC_A2_PHASE SHIFT_TRANSPORT_TYPED"

theorem actual_doubled_period_mul
    (C : ℝ → Matrix2) (hC : Continuous C) (hSC : ∀ t, C t ∈ su2)
    (hp : Function.Periodic C 1) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    let V := actualDoubleChronologicalTransport C hC hSC
    V (s+1) = V s * V 1 := by
  dsimp only
  let V := actualDoubleChronologicalTransport C hC hSC
  have pEq : actualShiftedNativeMatrixPath C hC 1 = actualShiftedNativeMatrixPath C hC 0 := by
    apply ContinuousMap.ext
    intro x
    change C (1+(x:ℝ)) = C (0+(x:ℝ))
    rw [zero_add,add_comm]
    exact hp _
  let P := {b : MatrixTimePath // ∀ x, b x ∈ su2}
  have pEq' : (⟨_, actualShiftedNativeMatrixPath_mem C hC hSC 1⟩ : P) =
      ⟨_, actualShiftedNativeMatrixPath_mem C hC hSC 0⟩ := Subtype.ext pEq
  have hPath := congrArg (fun p : P => nonflatMatrixTransport p.val p.property s) pEq'
  have hz : V 0 = 1 := actualDoubleChronologicalTransport_init C hC hSC
  have hzero := actualNativeShiftedTransport_reads_double hC hSC (r:=0) (by norm_num) hs
  change nonflatMatrixTransport (actualShiftedNativeMatrixPath C hC 0)
    (actualShiftedNativeMatrixPath_mem C hC hSC 0) s = V (0+s) * (V 0)ᴴ at hzero
  have hzero' : nonflatMatrixTransport (actualShiftedNativeMatrixPath C hC 0)
      (actualShiftedNativeMatrixPath_mem C hC hSC 0) s = V s := by
    simpa only [zero_add,hz,Matrix.conjTranspose_one,mul_one] using hzero
  have hr : V (1+s) * (V 1)ᴴ = V s :=
    (actualNativeShiftedTransport_reads_double hC hSC (r:=1) (by norm_num) hs).symm.trans
      (hPath.trans hzero')
  have hUnit : (V 1)ᴴ * V 1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp
      (actualDoubleChronologicalTransport_unitary C hC hSC (r:=1) (by norm_num))).1
  change V (s+1) = V s * V 1
  rw [add_comm s (1:ℝ),← hr,mul_assoc,hUnit,mul_one]

run_cmd do
  IO.eprintln "B2900_ARC_A2_PHASE PERIOD_TYPED"

theorem actual_doubled_common_initial_arc
    (C D : ℝ → Matrix2) (hC : Continuous C) (hD : Continuous D)
    (hSC : ∀ t, C t ∈ su2) (hSD : ∀ t, D t ∈ su2)
    {a : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 2) (hCD : EqOn C D (Icc (0:ℝ) a)) :
    EqOn (actualDoubleChronologicalTransport C hC hSC)
      (actualDoubleChronologicalTransport D hD hSD) (Icc (0:ℝ) a) := by
  let V := actualDoubleChronologicalTransport C hC hSC
  let W := actualDoubleChronologicalTransport D hD hSD
  have hsub : Icc (0:ℝ) a ⊆ Icc (0:ℝ) 2 := fun _ hs => ⟨hs.1,hs.2.trans ha2⟩
  intro s hs
  symm
  refine matrixODE_solution_unique (convex_Icc (0:ℝ) a) C V W (fun t _ => hSC t)
    (fun t ht => (actualDoubleChronologicalTransport_deriv C hC hSC (hsub ht)).mono hsub)
    (fun t ht => actualDoubleChronologicalTransport_unitary C hC hSC (hsub ht))
    ?_ (a:=0) ⟨le_rfl,ha⟩ ?_ hs
  · intro t ht
    rw [hCD ht]
    exact (actualDoubleChronologicalTransport_deriv D hD hSD (hsub ht)).mono hsub
  · exact (actualDoubleChronologicalTransport_init D hD hSD).trans
      (actualDoubleChronologicalTransport_init C hC hSC).symm

run_cmd do
  IO.eprintln "B2900_ARC_A2_PHASE COMMON_OVERSIGHT_TYPED"

theorem actual_signed_transport_keeps_its_time_one_period_product
    (B : ℝ → Matrix2) (hB : Continuous B) (hSu : ∀ t, B t ∈ su2)
    (hp : Function.Periodic B 1) (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) 1)
    (t : ℝ) (ht : δ+t ∈ Icc (0:ℝ) 1) :
    physicalSeamTransport B hB hSu δ (t+1) = physicalSeamTransport B hB hSu δ t *
      (nonflatMatrixHolonomy (actualShiftedNativeMatrixPath B hB 0)
        (actualShiftedNativeMatrixPath_mem B hB hSu 0) : Matrix2) := by
  let C : ℝ → Matrix2 := fun u => B (u-δ)
  have hC : Continuous C := hB.comp (continuous_id.sub continuous_const)
  have hSC : ∀ u, C u ∈ su2 := fun u => hSu (u-δ)
  let V := actualDoubleChronologicalTransport C hC hSC
  have hcper : Function.Periodic C 1 := by
    intro s
    change B (s+1-δ) = B (s-δ)
    rw [show s+1-δ = s-δ+1 by ring]
    exact hp _
  have hs := actual_doubled_period_mul C hC hSC hcper ht
  have h1 := actual_doubled_period_mul C hC hSC hcper hδ
  have hc1 := actual_shift_back_path B hB hSu δ hδ (s:=1) (by norm_num)
  have hU : (V δ)ᴴ * V δ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp
      (actualDoubleChronologicalTransport_unitary C hC hSC (r:=δ)
        ⟨hδ.1,by linarith [hδ.2]⟩)).1
  change V ((δ+t)+1) = V (δ+t) * V 1 at hs
  change V (δ+1) = V δ * V 1 at h1
  change V (δ+1) * (V δ)ᴴ = _ at hc1
  change V (δ+(t+1)) * (V δ)ᴴ = V (δ+t) * (V δ)ᴴ *
    nonflatMatrixTransport (actualShiftedNativeMatrixPath B hB 0)
      (actualShiftedNativeMatrixPath_mem B hB hSu 0) 1
  rw [← hc1,show δ+(t+1) = (δ+t)+1 by ring,hs,h1]
  simp only [mul_assoc]
  rw [← mul_assoc ((V δ)ᴴ) (V δ) (V 1 * (V δ)ᴴ),hU,one_mul]

theorem actual_signed_transport_mem_SU2 (B : ℝ → Matrix2) (hB : Continuous B)
    (hSu : ∀ t, B t ∈ su2) (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) 2)
    (t : ℝ) (ht : δ+t ∈ Icc (0:ℝ) 2) :
    physicalSeamTransport B hB hSu δ t ∈ SU2 := by
  let C : ℝ → Matrix2 := fun u => B (u-δ)
  have hC : Continuous C := hB.comp (continuous_id.sub continuous_const)
  have hSC : ∀ u, C u ∈ su2 := fun u => hSu (u-δ)
  have ha := actualDoubleChronologicalTransport_unitary C hC hSC ht
  have hb := actualDoubleChronologicalTransport_unitary C hC hSC hδ
  let g : SU2 := ⟨_,ha⟩
  let v : SU2 := ⟨_,hb⟩
  have hv : ((g * v⁻¹ : SU2) : Matrix2) ∈ SU2 := (g * v⁻¹ : SU2).property
  change ((g : Matrix2) * ((v⁻¹ : SU2) : Matrix2)) ∈ SU2 at hv
  rw [actualNativeSU2_inverse_is_star v] at hv
  exact hv


def ExpectedB2900OriginalDoubledMatrixSeam : Prop :=
  ∀ (B D : ℝ → Matrix2) (hB : Continuous B) (hD : Continuous D)
    (hSuB : ∀ u, B u ∈ su2) (hSuD : ∀ u, D u ∈ su2)
    (δ : ℝ), 0 < δ → δ ≤ 1/4 → EqOn B D (Icc (-δ) δ) →
    ∀ (t : ℝ), |t| < δ →
      physicalSeamTransport B hB hSuB δ t = physicalSeamTransport D hD hSuD δ t ∧
      physicalSeamTransport B hB hSuB δ t ∈ SU2 ∧
      (∀ s : ℝ, s ∈ Icc (0:ℝ) 1 →
        physicalSeamTransport B hB hSuB δ s =
          nonflatMatrixTransport (actualShiftedNativeMatrixPath B hB 0)
            (actualShiftedNativeMatrixPath_mem B hB hSuB 0) s) ∧
      (Function.Periodic B 1 →
        physicalSeamTransport B hB hSuB δ (t+1) = physicalSeamTransport B hB hSuB δ t *
         (nonflatMatrixHolonomy (actualShiftedNativeMatrixPath B hB 0)
           (actualShiftedNativeMatrixPath_mem B hB hSuB 0) : Matrix2))

theorem actual_doubled_matrix_transport_constructs_the_two_sided_seam :
    ExpectedB2900OriginalDoubledMatrixSeam := by
  intro B D hB hD hSB hSD δ hδ hsmall hEq t ht
  have hδε : δ ∈ Icc (0:ℝ) 1 := ⟨hδ.le, by linarith⟩
  have hδ' : δ ∈ Icc (0:ℝ) (2*δ) := ⟨hδ.le, by linarith⟩
  have hτ : δ+t ∈ Icc (0:ℝ) (2*δ) :=
    ⟨by linarith [(abs_lt.mp ht).1],by linarith [(abs_lt.mp ht).2]⟩
  have hτ₁ : δ+t ∈ Icc (0:ℝ) 1 := ⟨hτ.1,by linarith [hτ.2]⟩
  have hδ₂ : δ ∈ Icc (0:ℝ) 2 := ⟨hδ.le,by linarith⟩
  have hτ₂ : δ+t ∈ Icc (0:ℝ) 2 := ⟨hτ.1,by linarith [hτ.2]⟩
  refine ⟨?_,actual_signed_transport_mem_SU2 B hB hSB δ hδ₂ t hτ₂,
    fun s hs => actual_shift_back_path B hB hSB δ hδε hs,
    fun hp => actual_signed_transport_keeps_its_time_one_period_product B hB hSB hp δ hδε t hτ₁⟩
  have heq : EqOn (fun u => B (u-δ)) (fun u => D (u-δ)) (Icc (0:ℝ) (2*δ)) := by
    intro s hs
    exact hEq ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have h := actual_doubled_common_initial_arc (fun u => B (u-δ)) (fun u => D (u-δ))
    (hB.comp (continuous_id.sub continuous_const)) (hD.comp (continuous_id.sub continuous_const))
    (fun s => hSB (s-δ)) (fun s => hSD (s-δ)) (by positivity) (by linarith) heq
  change shiftedDoubled B hB hSB δ (δ+t) * (shiftedDoubled B hB hSB δ δ)ᴴ =
    shiftedDoubled D hD hSD δ (δ+t) * (shiftedDoubled D hD hSD δ δ)ᴴ
  exact congrArg₂ (fun U V : Matrix2 => U * Vᴴ) (h hτ) (h hδ')

run_cmd do
  IO.eprintln "B2900_ARC_A2_PHASE PURE_DUAL_PROOF_TYPED"

set_option maxHeartbeats 1200000 in
open Lean in
run_cmd do
  let home := `KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcDoubledMatrixSupport
  let roots : Array Name := #[`KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcDoubledMatrixSupport.actual_doubled_matrix_transport_constructs_the_two_sided_seam]
  let expected : Array (Name × String) := #[
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885, "actualNativeShiftedTransport_reads_double"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885, "actualDoubleChronologicalTransport_deriv"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885, "actualDoubleChronologicalTransport_unitary"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885, "actualNativeSU2_inverse_is_star")]
  let env ← getEnv
  let seen ← IO.mkRef roots
  let work ← IO.mkRef roots
  let hits ← IO.mkRef (#[] : Array (Name × Nat))
  for _ in List.range 400 do
    let entries ← work.get
    if entries.isEmpty then break
    let n := entries.back!
    work.set entries.pop
    let some item := env.find? n | throwError "B2900_ARC_A2_ROOT_MISSING {n}"
    let some proof := item.value? (allowOpaque := true) | continue
    let walk : BaseIO Unit := proof.forEach fun t => do
      if let .const child _ := t then
        let s := child.toString
        if s.startsWith home.toString || s.startsWith ("_private." ++ home.toString ++ ".") then
          unless (← seen.get).contains child do
            seen.modify (·.push child)
            work.modify (·.push child)
      if t.isApp then
        if let .const head _ := t.getAppFn then
          if expected.any (fun z => head.toString.endsWith ("." ++ z.2)) then
            hits.modify (·.push (head,t.getAppNumArgs'))
    liftM walk
  unless (← work.get).isEmpty do throwError "B2900_ARC_A2_PROOF_WALK_INCOMPLETE"
  let h ← hits.get
  for (owner,leaf) in expected do
    let hh := h.filter (fun t => t.1.toString.endsWith ("." ++ leaf))
    unless !hh.isEmpty do throwError "B2900_ARC_A2_NO_ACTUAL_CALL {leaf}"
    let applied := hh.foldl (fun n row => max n row.2) 0
    for (name,argc) in hh.filter (fun z => z.2 == applied) do
      let some v := env.find? name | throwError "B2900_ARC_A2_ACTUAL_HEAD_MISSING {name}"
      let mut known := 0
      let mut cursor := v.type
      let mut stopped := false
      for _ in List.range 400 do
        match cursor with
        | .forallE _ _ b _ => known := known + 1; cursor := b
        | .letE _ _ v b _ => cursor := b.instantiate1 v
        | .mdata _ b => cursor := b
        | _ => stopped := true; break
      unless stopped do throwError "B2900_ARC_A2_ACTUAL_TYPE_CENSUS_INCOMPLETE {name}"
      let origin := (env.getModuleIdxFor? name).map (fun i => env.header.moduleNames[i]!)
      unless origin == some owner && known > 0 && argc == known do
        throwError "B2900_ARC_A2_ACTUAL_BAD_ARITY {name} expected {known} applied {argc} owner {origin}"
    logInfo m!"B2900_ARC_A2_ORIGINAL_ACTUAL {leaf} argv={applied} module={owner}"
  for root in roots do
    let aa ← Lean.collectAxioms root
    unless aa.all (fun a => [`propext,`Classical.choice,`Quot.sound].contains a) do
      throwError "B2900_ARC_A2_NONSTANDARD_AXIOMS {root} {aa}"
    logInfo m!"B2900_ARC_A2_STD3 {root} {aa}"

end KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcDoubledMatrixSupport
