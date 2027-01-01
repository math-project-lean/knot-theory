import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Lp.PiLp


/-! Finite block estimates on the literal L2 product of one retained and
two end factors. The input cores need no norm: their unchanged dense
insertions supply every norm used here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalProductBound
universe u v w a b
variable {A : Type u} [AddCommGroup A] [Module ℝ A]
  {B : Bool→Type v} [∀i,AddCommGroup (B i)] [∀i,Module ℝ (B i)]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Bool→Type a} [∀i,NormedAddCommGroup (F i)] [∀i,NormedSpace ℝ (F i)]
  {Y : Type b} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (iA : A→ₗ[ℝ]E) (iB : ∀i,B i→ₗ[ℝ]F i)

private theorem decomposition (s : A×(∀i,B i)) :
    s=(s.1,0)+(0,Pi.single false (s.2 false))+(0,Pi.single true (s.2 true)) := by
  classical
  apply Prod.ext
  · simp
  · funext i
    cases i <;> simp

variable (T : A×(∀i,B i)→ₗ[ℝ]Y)

theorem three_columns (C0 C1 C2 : ℝ) (h0 : 0≤C0) (h1 : 0≤C1) (h2 : 0≤C2)
    (b0 : ∀s : A,‖T (s,0)‖≤C0*‖iA s‖)
    (b1 : ∀s : B false,‖T (0,Pi.single false s)‖≤C1*‖iB false s‖)
    (b2 : ∀s : B true,‖T (0,Pi.single true s)‖≤C2*‖iB true s‖)
    (s : A×(∀i,B i)) :
    ‖T s‖≤(C0+C1+C2)*‖WithLp.toLp 2 (iA s.1,WithLp.toLp 2 (fun i=>iB i (s.2 i)))‖ := by
  let t : WithLp 2 (E×PiLp 2 F) := WithLp.toLp 2 (iA s.1,WithLp.toLp 2 (fun i=>iB i (s.2 i)))
  have ha : ‖iA s.1‖≤‖t‖ := WithLp.norm_fst_le E t
  have hb (i : Bool) : ‖iB i (s.2 i)‖≤‖t‖ :=
    (PiLp.norm_apply_le t.snd i).trans (WithLp.norm_snd_le E t)
  calc
    ‖T s‖=‖T (s.1,0)+T (0,Pi.single false (s.2 false))+T (0,Pi.single true (s.2 true))‖ := by
      rw [←map_add,←map_add,←decomposition s]
    _≤‖T (s.1,0)‖+‖T (0,Pi.single false (s.2 false))‖+‖T (0,Pi.single true (s.2 true))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _≤C0*‖t‖+C1*‖t‖+C2*‖t‖ :=
      add_le_add (add_le_add ((b0 _).trans (mul_le_mul_of_nonneg_left ha h0))
        ((b1 _).trans (mul_le_mul_of_nonneg_left (hb false) h1)))
        ((b2 _).trans (mul_le_mul_of_nonneg_left (hb true) h2))
    _=(C0+C1+C2)*‖t‖ := by ring


section Tuple
variable (a : E) (b : ∀side,F side)

theorem tuple_norm_le :
    ‖WithLp.toLp 2 (a,WithLp.toLp 2 b)‖≤‖a‖+‖b false‖+‖b true‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp only [Fintype.sum_bool]
  change ‖a‖^2+(‖b true‖^2+‖b false‖^2)≤(‖a‖+‖b false‖+‖b true‖)^2
  nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg (b false)),
    mul_nonneg (norm_nonneg a) (norm_nonneg (b true)),
    mul_nonneg (norm_nonneg (b false)) (norm_nonneg (b true))]

theorem tuple_fst_le : ‖a‖≤‖WithLp.toLp 2 (a,WithLp.toLp 2 b)‖ := by
  let t : WithLp 2 (E×PiLp 2 F) := WithLp.toLp 2 (a,WithLp.toLp 2 b)
  exact WithLp.norm_fst_le E t

theorem tuple_side_le (side : Bool) :
    ‖b side‖≤‖WithLp.toLp 2 (a,WithLp.toLp 2 b)‖ := by
  let t : WithLp 2 (E×PiLp 2 F) := WithLp.toLp 2 (a,WithLp.toLp 2 b)
  exact (PiLp.norm_apply_le t.snd side).trans (WithLp.norm_snd_le E t)
end Tuple

#print axioms three_columns
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalProductBound
