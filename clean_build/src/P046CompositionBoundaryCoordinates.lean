import P046SymbolRD02
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open scoped Topology BigOperators
open Set Function

namespace P046.BoundaryExteriorCoordinates
open P046.ExteriorSymbol

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Slots (V : Type*) := Fin 8 → V

/-- Fixed exterior coordinates in degrees 0,1,2,3. The two-form coordinates
are the cyclic slots 12,20,01, so orientation and all three two-form slots
are retained. -/
def readout (b : Module.Basis (Fin 3) ℝ E) (ω : Graded (E := E) (V := V)) : Slots V :=
  ![ω 0 Fin.elim0,
    ω 1 ![b 0], ω 1 ![b 1], ω 1 ![b 2],
    ω 2 ![b 1,b 2], ω 2 ![b 2,b 0], ω 2 ![b 0,b 1], ω 3 b]

theorem readout_add (b : Module.Basis (Fin 3) ℝ E)
    (ω η : Graded (E := E) (V := V)) : readout b (ω+η) = readout b ω + readout b η := by
  funext j
  fin_cases j <;> rfl

theorem readout_smul (b : Module.Basis (Fin 3) ℝ E) (a : ℝ)
    (ω : Graded (E := E) (V := V)) : readout b (a • ω) = a • readout b ω := by
  funext j
  fin_cases j <;> rfl

def readoutLinear (b : Module.Basis (Fin 3) ℝ E) :
    Graded (E := E) (V := V) →ₗ[ℝ] Slots V where
  toFun := readout b
  map_add' := readout_add b
  map_smul' := readout_smul b

theorem two_swap (ω : E [⋀^Fin 2]→L[ℝ] V) (v w : E) :
    ω ![w,v] = -ω ![v,w] := by
  have h := ω.toAlternatingMap.map_swap ![v,w] (by decide : (0 : Fin 2) ≠ 1)
  convert h using 1
  apply congrArg ω
  funext j
  fin_cases j <;> rfl

theorem two_repeat (ω : E [⋀^Fin 2]→L[ℝ] V) (v : E) : ω ![v,v] = 0 :=
  ω.map_eq_zero_of_eq ![v,v] (i := 0) (j := 1) rfl (by decide)

/-- Exterior forms above the actual dimension three vanish; the infinite
graded notation therefore introduces no extra physical coordinates. -/
theorem above_three_eq_zero (b : Module.Basis (Fin 3) ℝ E) (q : ℕ) (hq : 3 < q)
    (ω : E [⋀^Fin q]→L[ℝ] V) : ω = 0 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro v hv
  have h := Fintype.card_le_of_injective v hv
  simp only [Fintype.card_fin] at h
  omega

theorem readout_zero (b : Module.Basis (Fin 3) ℝ E)
    (ω : Graded (E := E) (V := V)) (h : readout b ω = 0) : ω = 0 := by
  have h0 : ω 0 Fin.elim0 = 0 := congrFun h 0
  have h1 : ∀ j : Fin 3, ω 1 ![b j] = 0 := by
    intro j
    fin_cases j
    · exact congrFun h 1
    · exact congrFun h 2
    · exact congrFun h 3
  have h12 : ω 2 ![b 1,b 2] = 0 := congrFun h 4
  have h20 : ω 2 ![b 2,b 0] = 0 := congrFun h 5
  have h01 : ω 2 ![b 0,b 1] = 0 := congrFun h 6
  have h3 : ω 3 b = 0 := congrFun h 7
  have h2 : ∀ j k : Fin 3, ω 2 ![b j,b k] = 0 := by
    intro j k
    fin_cases j <;> fin_cases k
    · exact two_repeat _ _
    · exact h01
    · exact (two_swap (ω 2) (b 2) (b 0)).trans (by rw [h20, neg_zero])
    · exact (two_swap (ω 2) (b 0) (b 1)).trans (by rw [h01, neg_zero])
    · exact two_repeat _ _
    · exact h12
    · exact h20
    · exact (two_swap (ω 2) (b 1) (b 2)).trans (by rw [h12, neg_zero])
    · exact two_repeat _ _
  funext q
  match q with
  | 0 =>
      apply ContinuousAlternatingMap.ext
      intro v
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      change ω 0 v = 0
      simpa only [hv] using h0
  | 1 =>
      apply ContinuousAlternatingMap.toAlternatingMap_injective
      apply b.ext_alternating
      intro v _
      change ω 1 (fun j => b (v j)) = 0
      have hv : (fun j : Fin 1 => b (v j)) = ![b (v 0)] := by
        funext j; fin_cases j; rfl
      rw [hv]
      exact h1 (v 0)
  | 2 =>
      apply ContinuousAlternatingMap.toAlternatingMap_injective
      apply b.ext_alternating
      intro v _
      change ω 2 (fun j => b (v j)) = 0
      have hv : (fun j : Fin 2 => b (v j)) = ![b (v 0),b (v 1)] := by
        funext j; fin_cases j <;> rfl
      rw [hv]
      exact h2 (v 0) (v 1)
  | 3 =>
      apply ContinuousAlternatingMap.toAlternatingMap_injective
      apply b.ext_alternating
      intro v hv
      let e : Equiv.Perm (Fin 3) := Equiv.ofBijective v ⟨hv, Finite.surjective_of_injective hv⟩
      change ω 3 (b ∘ e) = 0
      change (ω 3).toAlternatingMap (b ∘ e) = 0
      change (ω 3).toAlternatingMap b = 0 at h3
      rw [(ω 3).toAlternatingMap.map_perm, h3, smul_zero]
  | q+4 => exact above_three_eq_zero b (q+4) (by omega) _

theorem readout_injective (b : Module.Basis (Fin 3) ℝ E) :
    Function.Injective (readout b (V := V)) := by
  intro ω η h
  have hz : readout b (ω-η) = 0 := by
    change readoutLinear b (ω-η) = 0
    rw [map_sub]
    change readout b ω - readout b η = 0
    rw [h, sub_self]
  exact sub_eq_zero.mp (readout_zero b (ω-η) hz)

def coord (b : Module.Basis (Fin 3) ℝ E) (j : Fin 3) : E →L[ℝ] ℝ :=
  (b.coord j).toContinuousLinearMap

@[simp] theorem coord_basis (b : Module.Basis (Fin 3) ℝ E) (j k : Fin 3) :
    coord b j (b k) = if j = k then 1 else 0 := by
  change b.repr (b k) j = _
  simp [Finsupp.single_apply, eq_comm]

def zeroForm (v : V) : E [⋀^Fin 0]→L[ℝ] V :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) v

def encode (b : Module.Basis (Fin 3) ℝ E) (a : Slots V) : Graded (E := E) (V := V)
  | 0 => zeroForm (a 0)
  | 1 => wedge (coord b 0) (zeroForm (a 1)) + wedge (coord b 1) (zeroForm (a 2)) +
      wedge (coord b 2) (zeroForm (a 3))
  | 2 => wedge (coord b 1) (wedge (coord b 2) (zeroForm (a 4))) +
      wedge (coord b 2) (wedge (coord b 0) (zeroForm (a 5))) +
      wedge (coord b 0) (wedge (coord b 1) (zeroForm (a 6)))
  | 3 => wedge (coord b 0) (wedge (coord b 1) (wedge (coord b 2) (zeroForm (a 7))))
  | _+4 => 0

theorem readout_encode (b : Module.Basis (Fin 3) ℝ E) (a : Slots V) :
    readout b (encode b a) = a := by
  funext j
  fin_cases j <;>
    simp [readout, encode, zeroForm, wedge_apply, Fin.sum_univ_succ, coord_basis, Fin.removeNth, Fin.tail, Fin.succAbove]

theorem encode_readout (b : Module.Basis (Fin 3) ℝ E) (ω : Graded (E := E) (V := V)) :
    encode b (readout b ω) = ω := by
  apply readout_injective b
  exact readout_encode b _

/-- This exact exterior basis is an equivalence, with no discarded degree
or extra copy of an antisymmetric coordinate. -/
def exteriorEquiv (b : Module.Basis (Fin 3) ℝ E) :
    Graded (E := E) (V := V) ≃ₗ[ℝ] Slots V where
  toFun := readout b
  invFun := encode b
  left_inv := encode_readout b
  right_inv := readout_encode b
  map_add' := readout_add b
  map_smul' := readout_smul b

end P046.BoundaryExteriorCoordinates
