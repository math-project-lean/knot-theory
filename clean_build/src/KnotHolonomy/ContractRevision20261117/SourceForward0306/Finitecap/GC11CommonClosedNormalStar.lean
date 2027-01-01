import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11ClosedNormalPieces
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11NormalLogarithmRays
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open GC03 GC04 GC05 GC06
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
/-- The fixed-base normal coordinate used below really is bismooth with its
explicit inverse on two open Euclidean domains, not just a labeling map. -/
theorem normalLog_coordinates (B : GC05Data D) (p : Coord m) :
    let U := (fun y : Coord m => (p,y)) ⁻¹' B.chart.target
    let V := (fun v : Coord m => (p,v)) ⁻¹' B.chart.source
    let ex := fun v : Coord m => (B.chart (p,v)).2
    IsOpen U ∧ IsOpen V ∧ ContDiffOn ℝ ∞ (normalLog B p) U ∧ ContDiffOn ℝ ∞ ex V ∧
    MapsTo (normalLog B p) U V ∧ MapsTo ex V U ∧ LeftInvOn ex (normalLog B p) U ∧ LeftInvOn (normalLog B p) ex V := by
  intro U V ex
  have cf : ContDiff ℝ ∞ (fun y : Coord m => (p,y)) := contDiff_const.prodMk contDiff_id
  have eb (v : Coord m) : (B.chart (p,v)).1 = p := by rw [B.forward]; rfl
  have ez (v : Coord m) : (p,ex v) = B.chart (p,v) := Prod.ext (eb v).symm rfl
  have lz (y : Coord m) (hy : y ∈ U) : (p,normalLog B p y) = B.chart.symm (p,y) := by
    apply Prod.ext
    swap
    · rfl
    have t := congrArg Prod.fst (B.chart.right_inv (show (p,y) ∈ B.chart.target from hy))
    rw [B.forward] at t
    exact t.symm
  refine ⟨B.chart.open_target.preimage cf.continuous,B.chart.open_source.preimage cf.continuous,
    (B.smooth_inverse.comp cf.contDiffOn (fun _ hy => hy)).snd,?_,?_,?_,?_,?_⟩
  · change ContDiffOn ℝ ∞ (fun v : Coord m => (B.chart (p,v)).2) V
    rw [B.forward]
    exact (B.smooth_forward.comp cf.contDiffOn (fun _ hv => hv)).snd
  · intro y hy; change (p,normalLog B p y) ∈ B.chart.source; rw [lz y hy]; exact B.chart.map_target hy
  · intro v hv; change (p,ex v) ∈ B.chart.target; rw [ez]; exact B.chart.map_source hv
  · intro y hy; change (B.chart (p,normalLog B p y)).2 = y
    rw [lz y hy,B.chart.right_inv hy]
  · intro v hv; change (B.chart.symm (p,ex v)).2 = v
    rw [ez,B.chart.left_inv hv]
/-- Compact supports within one genuine metric chart; no interchange of closure/intersection.
Each closed ball supplies its own endpoint pair bound inside the SAME original chart B. -/
theorem common_closed_normal_star (A : GC04Data D) (B : GC05Data D) (C : GC06Data B)
    (hio : I ⊆ O) (kc : IsCompact K) (U : K → Set (Coord m)) (uo : ∀ j,IsOpen (U j)) (ku : ∀ j : K,j.val ∈ U j) :
    ∃ (c r : K → ℝ) (a : Finset K),
      (∀ j : K,0 < c j ∧ 0 < r j ∧ StrongNormalBall B O j.val (c j) (r j) ∧ closure (pathBall g O j.val (c j)) ⊆ U j) ∧
      K ⊆ ⋃ j ∈ a, interior (closure (pathBall g O j.val (c j))) ∧
      ∀ T : Set K, T.Nonempty → ∀ x ∈ (⋂ j ∈ T,closure (pathBall g O j.val (c j))),
        StarConvex ℝ 0 (normalLog B x '' (⋂ j ∈ T,closure (pathBall g O j.val (c j)))) := by
  classical
  choose c hc r hr S small center seg using fun j : K => closed_native_piece_in_window A B C j.val j.property (U j) (uo j) (ku j)
  obtain ⟨a,ha⟩ := kc.elim_finite_subcover (fun j : K => interior (closure (pathBall g O j.val (c j)))) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,center _⟩)
  refine ⟨c,r,a,fun j => ⟨hc j,hr j,S j,small j⟩,ha,?_⟩
  intro T ne x hx
  apply normalLog_star B hio x _ hx
  intro y hy
  obtain ⟨j,hj⟩ := ne
  refine ⟨(seg j x (mem_iInter₂.mp hx j hj) y (mem_iInter₂.mp hy j hj)).1,?_⟩
  intro t ht
  exact mem_iInter₂.mpr (fun k hk => (seg k x (mem_iInter₂.mp hx k hk) y (mem_iInter₂.mp hy k hk)).2 t ht)
#print axioms normalLog_coordinates
#print axioms common_closed_normal_star
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
