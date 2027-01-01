import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04AllOrderActualFlow
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
abbrev DerivMat (m : ℕ) := Fin m → Mat m
def lower {m : ℕ} (d : DerivMat m) (i : Fin m) : Mat m :=
  fun l j => (2:ℝ)⁻¹*(d i l j + d j l i - d l i j)
def frameConnection {m : ℕ} (G : Mat m) (d : DerivMat m) (i : Fin m) : Mat m :=
  G⁻¹ * lower d i
/-- Exact link to the Christoffel coefficients of the original spray. -/
theorem connection_readback {m : ℕ} (g : MetricCoeff m) (q : Coord m) (k i j : Fin m) :
    frameConnection (g q) (metricPartial g q) i k j = christoffel g q k i j := by
  simp only [frameConnection,Matrix.mul_apply,lower,christoffel,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _; ring
theorem lower_torsion {m : ℕ} (d : DerivMat m) (ds : ∀ a b c, d a b c = d a c b) (k i j : Fin m) :
    lower d i k j = lower d j k i := by unfold lower; rw [ds k i j]; ring
theorem connection_torsion {m : ℕ} (G : Mat m) (d : DerivMat m)
    (ds : ∀ a b c, d a b c = d a c b) (k i j : Fin m) :
    frameConnection G d i k j = frameConnection G d j k i := by
  simp only [frameConnection,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => congrArg _ (lower_torsion _ ds l i j)
theorem lower_compat {m : ℕ} (d : DerivMat m) (ds : ∀ a b c, d a b c = d a c b) (i : Fin m) :
    d i = (lower d i).transpose + lower d i := by
  ext l j
  simp only [Matrix.add_apply,Matrix.transpose_apply,lower]
  rw [ds i j l,ds l j i,ds j l i]; ring
theorem connection_compat {m : ℕ} (G : Mat m) (d : DerivMat m) (sym : G.transpose = G)
    (hd : G.det ≠ 0) (ds : ∀ a b c, d a b c = d a c b) (i : Fin m) :
    d i = (frameConnection G d i).transpose * G + G * frameConnection G d i := by
  have eq : G * frameConnection G d i = lower d i := by
    rw [frameConnection,← mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mul]
  have eqt := congrArg Matrix.transpose eq
  rw [Matrix.transpose_mul,sym] at eqt
  rw [eq,eqt]; exact lower_compat d ds i
theorem connection_unique {m : ℕ} (G : Mat m) (d C : DerivMat m) (sym : G.transpose = G)
    (hd : G.det ≠ 0) (tors : ∀ k i j, C i k j = C j k i)
    (comp : ∀ i, d i = (C i).transpose * G + G * C i) :
    ∀ i, C i = frameConnection G d i := by
  let L := fun i => G * C i
  have ltors (l i j : Fin m) : L i l j = L j l i := by
    simp only [L,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (tors k i j)
  have eq (i l j : Fin m) : d i l j = L i j l + L i l j := by
    have hh : (L i).transpose = (C i).transpose * G := by dsimp [L]; rw [Matrix.transpose_mul,sym]
    rw [comp i,←hh]; rfl
  have low (i : Fin m) : lower d i = L i := by
    ext l j
    simp only [lower,eq]
    rw [ltors j i l,ltors i j l,ltors l j i]; ring
  intro i
  rw [frameConnection,low]; dsimp [L]; rw [←mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mul]
#print axioms connection_readback
#print axioms connection_torsion
#print axioms connection_compat
#print axioms connection_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
