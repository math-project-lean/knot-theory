import KnotHolonomy.Family.TwoBoxProjection
import KnotHolonomy.Geometry.PositiveDiagramRealization
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramBridge

/-! Literal two-word integer-plus-reciprocal numerator. No original curve,
whole movie, named Conway equality or embedding certificate is an input.
Open embeddings are asserted on their closed source intervals only. -/
noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff BigOperators
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Family.TwoTermRationalNumerator
open KnotHolonomy.Geometry KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.DiagramEquivalence
open IntegerTwistTangle NormalizedIntegerTangle TwoBoxTangleClosure
abbrev R3 := SphereChart.R3
abbrev FreeEndpointIndex := Fin 2 × Fin 2
local instance : Fact (Module.finrank ℝ SphereChart.E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

def freeEndpoint (p : FreeEndpointIndex) : R3 :=
  ![8*(p.1.val:ℝ)-4, SmoothTwistBox.strandSign p.2, 0]

theorem freeEndpoint_injective : Function.Injective freeEndpoint := by
  intro p q h
  rcases p with ⟨p,i⟩; rcases q with ⟨q,j⟩
  have hx := congrFun h 0
  have hy := congrFun h 1
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j
  all_goals
    solve
    | rfl
    | norm_num [freeEndpoint, SmoothTwistBox.strandSign] at hx
    | norm_num [freeEndpoint, SmoothTwistBox.strandSign] at hy

def directedBox {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 4) (s : ℝ) : R3 :=
  ![leftBox u 0 s, rightReciprocalBox v 0 (1-s),
    leftBox u 1 (1-s), rightReciprocalBox v 1 s] i

theorem directedBox_eq {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 4) (s : ℝ) :
    directedBox u v i s = TwoBoxClosedCurve.directedBox u (negateWord v) i s := by
  fin_cases i <;> simp [directedBox, TwoBoxClosedCurve.directedBox,
    rightReciprocalBox_eq_negateWord]

def extendedBox {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 4) (s : ℝ) : R3 :=
  directedBox u v i s + TwoBoxClosedCurve.previousConnection i s +
    TwoBoxClosedCurve.followingConnection i s - TwoBoxClosedCurve.boxRay i s -
    TwoBoxClosedCurve.boxRay i s

theorem extendedBox_eq {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 4) (s : ℝ) :
    extendedBox u v i s = TwoBoxClosedCurve.extendedBox u (negateWord v) i s := by
  simp only [extendedBox, TwoBoxClosedCurve.extendedBox, directedBox_eq]

def prescribedArc {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 8) (s : ℝ) : R3 :=
  if i.val % 2 = 0 then directedBox u v (TwoBoxClosedCurve.pairIndex i) s
  else TwoBoxClosedCurve.actualConnection (TwoBoxClosedCurve.pairIndex i) s

def arc {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 8) (s : ℝ) : R3 :=
  if i.val % 2 = 0 then extendedBox u v (TwoBoxClosedCurve.pairIndex i) s
  else TwoBoxClosedCurve.actualConnection (TwoBoxClosedCurve.pairIndex i) s

theorem arc_eq {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 8) (s : ℝ) :
    arc u v i s = TwoBoxClosedCurve.arc u (negateWord v) i s := by
  simp only [arc, TwoBoxClosedCurve.arc, extendedBox_eq, ite_apply]

private theorem arc_fun_eq {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    arc u v = TwoBoxClosedCurve.arc u (negateWord v) := funext fun i => funext (arc_eq u v i)

private theorem prescribed_eq {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 8) (s : ℝ) : prescribedArc u v i s =
    TwoBoxClosedCurve.prescribedArc u (negateWord v) i s := by
  simp only [prescribedArc, TwoBoxClosedCurve.prescribedArc, directedBox_eq, ite_apply]

def numeratorData {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    FiniteRegularArcCircle.Data 8 R3 where
  two_le := by norm_num
  length := TwoBoxClosedCurve.arcLength
  length_pos := TwoBoxClosedCurve.arcLength_pos
  arc := arc u v
  arc_smooth := by simpa only [arc_fun_eq] using TwoBoxClosedCurve.arc_smooth u (negateWord v)
  arc_regular := by simpa only [arc_fun_eq] using TwoBoxClosedCurve.arc_regular u (negateWord v)
  seam := by simpa only [arc_fun_eq] using TwoBoxClosedCurve.arc_seam u (negateWord v)
  incidence := by simpa only [arc_fun_eq] using TwoBoxClosedCurve.arc_incidence u (negateWord v)

private theorem data_ext {D E : FiniteRegularArcCircle.Data 8 R3}
    (hl : D.length=E.length) (ha : D.arc=E.arc) : D=E := by
  cases D
  cases E
  dsimp only at hl ha
  cases hl
  cases ha
  rfl

theorem numeratorData_eq {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    numeratorData u v = TwoBoxClosedCurve.data u (negateWord v) := by
  exact data_ext (D:=numeratorData u v) (E:=TwoBoxClosedCurve.data u (negateWord v)) rfl (arc_fun_eq u v)

def openLength (i : Fin 2) : ℝ := ![7,1] i

def openPiece {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (j : Fin 5) (s : ℝ) : R3 := (numeratorData u v).piece j.val s

def openJump {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (j : Fin 4) (s : ℝ) : R3 := (numeratorData u v).jump j.val s

def openArc {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 2) (s : ℝ) : R3 :=
  if i = 0 then openPiece u v 0 s + ∑ j : Fin 4, openJump u v j s
  else rightReciprocalBox v 1 s

theorem openArc_smooth {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 2) : ContDiff ℝ ∞ (openArc u v i) := by
  unfold openArc
  split_ifs
  · apply ((numeratorData u v).piece_smooth 0).add
    apply ContDiff.sum
    intro j _
    exact (numeratorData u v).jump_smooth j.val (by have h:=j.isLt; omega)
  · simp only [rightReciprocalBox_eq_negateWord]
    exact (rightBox_isSmoothEmbedding (negateWord v) 1).contMDiff.contDiff

def rawNumerator {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) : ℝ → R3 :=
  (numeratorData u v).rawCurve

private theorem data_clock {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 8) : (numeratorData u v).clock i.val = TwoBoxClosedCurve.arcOffset i := by
  rw [numeratorData_eq]; exact TwoBoxClosedCurve.data_clock_eq _ _ i

private theorem data_period {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    (numeratorData u v).period = 28 := by
  rw [numeratorData_eq]; exact TwoBoxClosedCurve.data_period_eq _ _

theorem openArc_zero_eq_raw {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 7) : openArc u v 0 s = rawNumerator u v s := by
  let D := numeratorData u v
  have hsum : (∑ j ∈ Finset.range 7, D.jump j s) = ∑ j ∈ Finset.range 4, D.jump j s := by
    apply (Finset.sum_subset (Finset.range_mono (by norm_num : 4≤7)) ?_).symm
    intro j hj hnot
    have hj' : j < 7 := Finset.mem_range.mp hj
    have hj4 : 4 ≤ j := by simpa only [Finset.mem_range, not_lt] using hnot
    have cases : j=4 ∨ j=5 ∨ j=6 := by omega
    rcases cases with rfl | rfl | rfl
    · by_cases h : s<7
      · have hc : D.clock 5 = 7 := data_clock u v 5
        simp [FiniteRegularArcCircle.Data.jump,hc,not_le.mpr h]
      · have he : s=7 := by linarith [hs.2]
        subst s
        have hg := (D.piece_seam 4 (by norm_num)).self_of_nhds
        have hc : D.clock 5 = 7 := data_clock u v 5
        rw [hc] at hg
        simp [FiniteRegularArcCircle.Data.jump,hc,hg]
    · have hc : D.clock 6 = 17 := data_clock u v 6
      simp [FiniteRegularArcCircle.Data.jump,hc,show ¬(17:ℝ)≤s by linarith [hs.2]]
    · have hc : D.clock 7 = 18 := data_clock u v 7
      simp [FiniteRegularArcCircle.Data.jump,hc,show ¬(18:ℝ)≤s by linarith [hs.2]]
  simp only [openArc, openPiece, openJump, rawNumerator,
    FiniteRegularArcCircle.Data.rawCurve]
  change D.piece 0 s + ∑ j : Fin 4, D.jump j.val s = D.piece 0 s + ∑ j ∈ Finset.range 7, D.jump j s
  rw [hsum]
  congr 1

private theorem deriv_closed_eq (f g : ℝ → R3) (L : ℝ) (hL : 0<L)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ s∈Icc (0:ℝ) L, f s=g s) {s : ℝ} (hs : s∈Icc (0:ℝ) L) :
    deriv f s=deriv g s := by
  have hud := uniqueDiffOn_Icc hL s hs
  have ht := ((hg.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt).congr_of_mem he hs
  have hf' : HasDerivWithinAt f (deriv f s) (Icc (0:ℝ) L) s :=
    (hf.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
  exact (hf'.derivWithin hud).symm.trans (ht.derivWithin hud)

theorem openArc_regular {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 2) {s : ℝ} (hs : s ∈ Icc 0 (openLength i)) :
    deriv (openArc u v i) s ≠ 0 := by
  fin_cases i
  · change deriv (openArc u v 0) s ≠ 0
    change s ∈ Icc (0:ℝ) 7 at hs
    rw [deriv_closed_eq _ _ 7 (by norm_num) (openArc_smooth u v 0)
      (numeratorData u v).rawCurve_smooth (fun _ h => openArc_zero_eq_raw u v h) hs]
    exact (numeratorData u v).rawCurve_regular s (by rw [data_period]; exact ⟨hs.1,by simpa [openLength] using lt_of_le_of_lt hs.2 (by norm_num : (7:ℝ)<28)⟩)
  · change deriv (openArc u v 1) s ≠ 0
    have he : openArc u v 1 = TwoBoxClosedCurve.directedBox u (negateWord v) 3 := by
      funext s; simp [openArc,TwoBoxClosedCurve.directedBox,rightReciprocalBox_eq_negateWord]
    rw [he]
    exact TwoBoxClosedCurve.directedBox_regular _ _ 3 s

def numeratorCircle {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) : Circle → R3 :=
  (numeratorData u v).circleCurve

theorem numeratorCircle_eq {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (z : Circle) : numeratorCircle u v z = TwoBoxClosedCurve.circleCurve u (negateWord v) z := by
  simp only [numeratorCircle,numeratorData_eq,TwoBoxClosedCurve.circleCurve]

theorem numeratorCircle_scaled_exp_arc {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 8) {s : ℝ} (hs : s ∈ Icc 0 (TwoBoxClosedCurve.arcLength i)) :
    numeratorCircle u v (Circle.exp (2*Real.pi/28*(TwoBoxClosedCurve.arcOffset i+s))) =
      prescribedArc u v i s := by
  rw [numeratorCircle_eq,prescribed_eq]
  exact TwoBoxClosedCurve.circleCurve_scaled_exp_arc _ _ i hs

theorem numeratorCircle_range {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    Set.range (numeratorCircle u v) =
    ⋃ i : Fin 8, prescribedArc u v i '' Icc 0 (TwoBoxClosedCurve.arcLength i) := by
  simp_rw [funext (numeratorCircle_eq u v),funext (prescribed_eq u v _)]
  exact TwoBoxClosedCurve.circleCurve_range _ _

theorem numeratorCircle_isSmoothEmbedding {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ,R3) ∞ (numeratorCircle u v) :=
  (numeratorData u v).circleCurve_isSmoothEmbedding

def numeratorSpaceEmbedding {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    TauCeti.SmoothCircleEmbedding 𝓘(ℝ,R3) R3 :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (numeratorCircle u v) (numeratorCircle_isSmoothEmbedding u v)

def numeratorRepresentative {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) : KnotType.Representative :=
  OrientedDoubleTwistEmbedding.representativeOfSpaceEmbedding (numeratorSpaceEmbedding u v)

theorem numeratorRepresentative_apply {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) (z : Circle) :
    numeratorRepresentative u v z = OrientedSphereChart.embedding (numeratorCircle u v z) := rfl

def numeratorKnot {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) : KnotType.Knot :=
  KnotType.mk (numeratorRepresentative u v)

def evenNumeratorRepresentative (n k : ℕ) (a b : HalfTurn) : KnotType.Representative :=
  numeratorRepresentative (constantWord (2*n) a) (constantWord (2*k) b)

def evenNumeratorKnot (n k : ℕ) (a b : HalfTurn) : KnotType.Knot :=
  KnotType.mk (evenNumeratorRepresentative n k a b)

private theorem negate_negate {N : ℕ} (w : Word N) : negateWord (negateWord w) = w := by
  funext j; cases h:w j <;> simp [negateWord,negateTurn,h]

theorem pureQuarterTurn_comparison {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) (z : Circle) :
    numeratorCircle u (negateWord v) z = TwoBoxClosedCurve.circleCurve u v z := by
  rw [numeratorCircle_eq,negate_negate]

def numeratorDiagram {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) : Diagram :=
  TwoBoxProjection.diagram u (negateWord v)


private theorem raw_arc {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 8) {s : ℝ} (hs : s∈Icc 0 (TwoBoxClosedCurve.arcLength i)) :
    rawNumerator u v (TwoBoxClosedCurve.arcOffset i+s)=prescribedArc u v i s := by
  have h := (numeratorData u v).rawCurve_arc i s hs
  rw [data_clock] at h
  have he := TwoBoxClosedCurve.arc_eq_prescribed u (negateWord v) i hs
  exact h.trans ((arc_eq u v i s).trans (he.trans (prescribed_eq u v i s).symm))

private theorem circle_raw {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    {s : ℝ} (hs : s∈Icc (0:ℝ) 28) :
    numeratorCircle u v (Circle.exp (2*Real.pi/28*s))=rawNumerator u v s := by
  have h := (numeratorData u v).circleCurve_scaled_exp s
  rw [data_period] at h
  exact h.trans ((numeratorData u v).periodicCurve_eq_raw s (by simpa only [data_period] using hs))

private theorem open_one {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : openArc u v 1 s=rawNumerator u v (17+s) := by
  have h := raw_arc u v 6 hs
  simpa [TwoBoxClosedCurve.arcOffset,prescribedArc,directedBox,
    TwoBoxClosedCurve.pairIndex,openArc] using h.symm

private theorem open_clock {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 2) {s : ℝ} (hs : s∈Icc 0 (openLength i)) :
    openArc u v i s=rawNumerator u v ((![0,17] i)+s) := by
  fin_cases i
  · change s∈Icc (0:ℝ) 7 at hs
    change openArc u v 0 s=rawNumerator u v (0+s)
    simpa using openArc_zero_eq_raw u v hs
  · change s∈Icc (0:ℝ) 1 at hs
    simpa using open_one u v hs

private theorem open_clock_mem {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 2) {s : ℝ} (hs : s∈Icc 0 (openLength i)) :
    (![0,17] i)+s∈Ico (0:ℝ) (numeratorData u v).period := by
  rw [data_period]
  fin_cases i <;> norm_num [openLength] at hs ⊢ <;> constructor <;> linarith [hs.1,hs.2]

private theorem open_start_zero {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    openArc u v 0 0=freeEndpoint (0,0) := by
  rw [openArc_zero_eq_raw u v (by norm_num)]
  have h := raw_arc u v 0 (s:=0) (by norm_num [TwoBoxClosedCurve.arcLength])
  norm_num [TwoBoxClosedCurve.arcOffset,prescribedArc,directedBox,TwoBoxClosedCurve.pairIndex] at h
  rw [h,TwoBoxClosedCurve.leftBox_start]
  norm_num [freeEndpoint]

private theorem open_end_zero {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    openArc u v 0 7=freeEndpoint (0,1) := by
  rw [openArc_zero_eq_raw u v (by norm_num)]
  have h := raw_arc u v 4 (s:=1) (by norm_num [TwoBoxClosedCurve.arcLength])
  norm_num [TwoBoxClosedCurve.arcOffset,prescribedArc,directedBox,TwoBoxClosedCurve.pairIndex] at h
  rw [h,TwoBoxClosedCurve.leftBox_start]
  norm_num [freeEndpoint]

private theorem open_start_one {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    openArc u v 1 0=freeEndpoint (1,1) := by
  simp only [openArc,show (1:Fin 2)≠0 by decide,rightReciprocalBox_eq_negateWord]
  rw [TwoBoxClosedCurve.rightBox_start]
  norm_num [freeEndpoint,SmoothTwistBox.strandSign]

private theorem open_end_one {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    openArc u v 1 1=freeEndpoint (1,0) := by
  simp only [openArc,show (1:Fin 2)≠0 by decide,rightReciprocalBox_eq_negateWord]
  rw [TwoBoxClosedCurve.rightBox_end]
  norm_num [freeEndpoint,SmoothTwistBox.strandSign]

theorem openArc_endpoints {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    (openArc u v 0 0,openArc u v 0 7,openArc u v 1 0,openArc u v 1 1)=
    (freeEndpoint (0,0),freeEndpoint (0,1),freeEndpoint (1,1),freeEndpoint (1,0)) := by
  rw [open_start_zero,open_end_zero,open_start_one,open_end_one]

theorem openArc_restricted_isEmbedding {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) (i : Fin 2) :
    IsEmbedding (fun s : {s:ℝ // s∈Icc 0 (openLength i)} => openArc u v i s) := by
  refine (Continuous.isClosedEmbedding ((openArc_smooth u v i).continuous.comp continuous_subtype_val) ?_).isEmbedding
  intro s t h
  change openArc u v i s.val=openArc u v i t.val at h
  rw [open_clock u v i s.2,open_clock u v i t.2] at h
  have he := (numeratorData u v).rawCurve_injOn (open_clock_mem u v i s.2) (open_clock_mem u v i t.2) h
  exact Subtype.ext (add_left_cancel he)

theorem openArc_disjoint {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    Disjoint (openArc u v 0 '' Icc (0:ℝ) 7) (openArc u v 1 '' Icc (0:ℝ) 1) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  rw [openArc_zero_eq_raw u v hs,open_one u v ht] at he
  have he' := (numeratorData u v).rawCurve_injOn
    (open_clock_mem u v 1 ht) (by simpa using open_clock_mem u v 0 hs) he
  norm_num at he'
  linarith [hs.2,ht.1]

theorem openArc_boundary_range {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    (⋃ i:Fin 2,openArc u v i '' ({0,openLength i}:Set ℝ))=Set.range freeEndpoint := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨i,hi⟩
    rcases hi with ⟨s,hs,rfl⟩
    fin_cases i <;> simp [openLength] at hs
    · rcases hs with h|h <;> subst s
      · exact ⟨(0,0),(open_start_zero u v).symm⟩
      · exact ⟨(0,1),(open_end_zero u v).symm⟩
    · rcases hs with h|h <;> subst s
      · exact ⟨(1,1),(open_start_one u v).symm⟩
      · exact ⟨(1,0),(open_end_one u v).symm⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    fin_cases i <;> fin_cases j <;> apply Set.mem_iUnion.mpr
    · exact ⟨0,0,by simp [openLength],open_start_zero u v⟩
    · exact ⟨0,7,by simp [openLength],open_end_zero u v⟩
    · exact ⟨1,1,by simp [openLength],open_end_one u v⟩
    · exact ⟨1,0,by simp [openLength],open_start_one u v⟩

private theorem first_piece_open {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 8) (hi : i.val<5) {s : ℝ} (hs : s∈Icc 0 (TwoBoxClosedCurve.arcLength i)) :
    prescribedArc u v i s=openArc u v 0 (TwoBoxClosedCurve.arcOffset i+s) := by
  have hb : TwoBoxClosedCurve.arcOffset i+s∈Icc (0:ℝ) 7 := by
    fin_cases i <;> norm_num at hi <;> norm_num [TwoBoxClosedCurve.arcOffset,TwoBoxClosedCurve.arcLength,
      TwoBoxClosedCurve.connectionLength,TwoBoxClosedCurve.pairIndex] at hs ⊢ <;>
      constructor <;> linarith [hs.1,hs.2]
  rw [openArc_zero_eq_raw u v hb]
  exact (raw_arc u v i hs).symm

theorem numeratorCircle_open_caps_range {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    Set.range (numeratorCircle u v)=
    (openArc u v 0 '' Icc (0:ℝ) 7) ∪ (openArc u v 1 '' Icc (0:ℝ) 1) ∪
    (TwoBoxNumeratorCaps.bottomCap '' Icc (0:ℝ) 10) ∪
    (TwoBoxNumeratorCaps.topCap '' Icc (0:ℝ) 10) := by
  apply Set.Subset.antisymm
  · rw [numeratorCircle_range]
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i,hi'⟩
    rcases hi' with ⟨s,hs,rfl⟩
    by_cases hi:i.val<5
    · have he := first_piece_open u v i hi hs
      have hb : TwoBoxClosedCurve.arcOffset i+s∈Icc (0:ℝ) 7 := by
        fin_cases i <;> norm_num at hi <;> norm_num [TwoBoxClosedCurve.arcOffset,TwoBoxClosedCurve.arcLength,
          TwoBoxClosedCurve.connectionLength,TwoBoxClosedCurve.pairIndex] at hs ⊢ <;>
          constructor <;> linarith [hs.1,hs.2]
      exact Or.inl (Or.inl (Or.inl ⟨_,hb,he.symm⟩))
    · have hh : i=5 ∨ i=6 ∨ i=7 := by
        have hv : i.val=5 ∨ i.val=6 ∨ i.val=7 := by omega
        rcases hv with hv|hv|hv
        · exact Or.inl (Fin.ext hv)
        · exact Or.inr (Or.inl (Fin.ext hv))
        · exact Or.inr (Or.inr (Fin.ext hv))
      rcases hh with rfl|rfl|rfl
      · exact Or.inl (Or.inr ⟨s,hs,rfl⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨s,hs,rfl⟩))
      · exact Or.inr ⟨s,hs,rfl⟩
  · rintro x (((⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)|⟨s,hs,rfl⟩)|⟨s,hs,rfl⟩)
    · refine ⟨Circle.exp (2*Real.pi/28*s),?_⟩
      exact (circle_raw u v (by constructor <;> linarith [hs.1,hs.2])).trans (openArc_zero_eq_raw u v hs).symm
    · refine ⟨Circle.exp (2*Real.pi/28*(17+s)),?_⟩
      exact (circle_raw u v (by constructor <;> linarith [hs.1,hs.2])).trans (open_one u v hs).symm
    · exact ⟨_,numeratorCircle_scaled_exp_arc u v 5 hs⟩
    · exact ⟨_,numeratorCircle_scaled_exp_arc u v 7 hs⟩

theorem numeratorHeight_compatible {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    CompatibleHeight (numeratorDiagram u v) (fun z => numeratorCircle u v z 2) where
  smooth := (contDiff_apply ℝ ℝ (2:Fin 3)).contMDiff.comp (numeratorCircle_isSmoothEmbedding u v).contMDiff
  order := by
    intro c
    simp only [numeratorDiagram,TwoBoxProjection.diagram,TwoBoxProjection.physicalOver,
      TwoBoxProjection.height,numeratorCircle_eq,decide_eq_true_eq]

theorem numerator_positive_realize {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    PositiveDiagramRealization.realize (numeratorDiagram u v)=numeratorKnot u v := by
  have he : PositiveDiagramRealization.realizationWithHeight (numeratorDiagram u v)
      (fun z=>numeratorCircle u v z 2) (numeratorHeight_compatible u v)=numeratorRepresentative u v := by
    apply TauCeti.SmoothEmbedding.ext
    intro z
    rw [PositiveDiagramRealization.realizationWithHeight_apply,numeratorRepresentative_apply]
    apply congrArg OrientedSphereChart.embedding
    ext j
    fin_cases j <;> simp [PlanarLift.lift,numeratorDiagram,TwoBoxProjection.diagram,
      TwoBoxProjection.projectedPlane,TwoBoxProjection.project,numeratorCircle_eq]
  exact (PositiveDiagramRealization.height_realization_eq_canonical
    (numeratorHeight_compatible u v)).symm.trans (congrArg KnotType.mk he)

/-- Height reflection on the actual four-dimensional round ambient space. -/
def ambientPlaneMirror : SphereChart.E4 ≃ₗᵢ[ℝ] SphereChart.E4 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j:Fin 4 =>
    if j=3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem ambientPlaneMirror_apply (x : SphereChart.E4) :
    ambientPlaneMirror x=WithLp.toLp 2 ![x 0,x 1,x 2,-x 3] := by
  ext j; fin_cases j <;> simp [ambientPlaneMirror,LinearIsometryEquiv.piLpCongrRight_apply]

def spherePlaneMirror : KnotType.S3 ≃ₘ⟮𝓡 3,𝓡 3⟯ KnotType.S3 where
  toEquiv := ambientPlaneMirror.unitSphereEquiv
  contMDiff_toFun := ambientPlaneMirror.toLinearIsometry.isSmoothEmbedding_unitSphereMap.contMDiff
  contMDiff_invFun := ambientPlaneMirror.symm.toLinearIsometry.isSmoothEmbedding_unitSphereMap.contMDiff

theorem spherePlaneMirror_positiveChart (x : SphereChart.R3) :
    spherePlaneMirror (OrientedSphereChart.embedding x)=OrientedSphereChart.embedding (planeMirror x) := by
  apply Subtype.ext
  change ambientPlaneMirror (OrientedSphereChart.ambientMap x)=OrientedSphereChart.ambientMap (planeMirror x)
  rw [ambientPlaneMirror_apply,OrientedSphereChart.ambientMap_formula,
    OrientedSphereChart.ambientMap_formula,planeMirror_squaredRadius]
  ext j; fin_cases j <;> simp [planeMirror] <;> ring

private theorem directed_mirror {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 4) (s : ℝ) : directedBox (negateWord u) (negateWord v) i s=planeMirror (directedBox u v i s) := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [directedBox,leftBox,rightReciprocalBox,rightPlacement,leftPlacement,
      normalizedMap_negateWord,planeMirror]

private theorem connection_mirror (i : Fin 4) (s : ℝ) :
    planeMirror (TwoBoxClosedCurve.actualConnection i s)=TwoBoxClosedCurve.actualConnection i s := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [TwoBoxClosedCurve.actualConnection,planeMirror,upperConnection,lowerConnection,
      TwoBoxNumeratorCaps.topCap_height_zero,TwoBoxNumeratorCaps.bottomCap_height_zero]

private theorem prescribed_mirror {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 8) (s : ℝ) : prescribedArc (negateWord u) (negateWord v) i s=planeMirror (prescribedArc u v i s) := by
  unfold prescribedArc
  split_ifs
  · exact directed_mirror u v _ s
  · exact (connection_mirror _ s).symm

/-- Literal mirror on every Circle source; no ambient isotopy of a mirror is claimed. -/
theorem numeratorCircle_negateWords {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) (z : Circle) :
    numeratorCircle (negateWord u) (negateWord v) z=planeMirror (numeratorCircle u v z) := by
  have hm : numeratorCircle u v z∈Set.range (numeratorCircle u v) := ⟨z,rfl⟩
  rw [numeratorCircle_range] at hm
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hm
  obtain ⟨s,hs,he⟩ := hi
  have hz : z=Circle.exp (2*Real.pi/28*(TwoBoxClosedCurve.arcOffset i+s)) :=
    (numeratorCircle_isSmoothEmbedding u v).isEmbedding.injective
      (he.symm.trans (numeratorCircle_scaled_exp_arc u v i hs).symm)
  rw [hz,numeratorCircle_scaled_exp_arc _ _ i hs,numeratorCircle_scaled_exp_arc u v i hs]
  exact prescribed_mirror u v i s

theorem numeratorRepresentative_negateWords {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) (z : Circle) :
    numeratorRepresentative (negateWord u) (negateWord v) z=spherePlaneMirror (numeratorRepresentative u v z) := by
  rw [numeratorRepresentative_apply,numeratorRepresentative_apply,numeratorCircle_negateWords]
  exact (spherePlaneMirror_positiveChart _).symm
end KnotHolonomy.Family.TwoTermRationalNumerator
