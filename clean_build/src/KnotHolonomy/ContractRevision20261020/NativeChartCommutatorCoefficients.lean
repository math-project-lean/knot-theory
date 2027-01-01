import KnotHolonomy.ContractRevision20261020.NativeUniformCommutatorBound

/-! The exact finite scalar polynomial of the original fiber commutator
in any fixed actual adjoint chart. Its constants come from the SAME actual
su(2) model and the SAME fixed basis. The chart identification uses the
given unitary conjugation law; no measurable moving frame is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeWeakCurvatureConstruction NativeUniformCommutatorBound

variable {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)

/-- The actual commutator structure constants in the fixed original basis. -/
def nativeCommutatorConstant (out left right : Fin r) : ℝ :=
  b.repr (actualCommutator SU2Model (b left) (b right)) out

theorem nativeModelCommutator_coefficient (A B : AdjointModel) (out : Fin r) :
    b.repr (actualCommutator SU2Model A B) out =
      ∑ left : Fin r, ∑ right : Fin r,
        nativeCommutatorConstant b out left right * b.repr A left * b.repr B right := by
  classical
  let C := commutatorBilinear SU2Model
  let L := b.coord out
  have hA : C A = ∑ i : Fin r, b.repr A i • C (b i) := by
    calc
      C A = C (∑ i : Fin r, b.repr A i • b i) := congrArg C (b.sum_repr A).symm
      _ = _ := by rw [map_sum]; simp_rw [map_smul]
  have hB (i : Fin r) : C (b i) B = ∑ j : Fin r, b.repr B j • C (b i) (b j) := by
    calc
      C (b i) B = C (b i) (∑ j : Fin r, b.repr B j • b j) :=
        congrArg (C (b i)) (b.sum_repr B).symm
      _ = _ := by rw [map_sum]; simp_rw [map_smul]
  change L (C A B) = _
  rw [hA]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hB, map_sum]
  simp only [map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change b.repr A i * (b.repr B j * b.repr (actualCommutator SU2Model (b i) (b j)) out) =
    b.repr (actualCommutator SU2Model (b i) (b j)) out * b.repr A i * b.repr B j
  ring

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- The literal original fixed-chart commutator coefficient is that SAME
finite scalar polynomial, at each point where the original chart exists. -/
theorem nativeChartCommutator_coefficient (q x : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hx : x ∈ (trivializationAt AdjointModel (Fiber E) q).baseSet)
      (A B : Fiber E x) (out : Fin r),
      b.repr ((trivializationAt AdjointModel (Fiber E) q)
        ⟨x,actualCommutator (E.Fiber x) A B⟩).2 out =
        ∑ left : Fin r, ∑ right : Fin r,
          nativeCommutatorConstant b out left right *
            b.repr ((trivializationAt AdjointModel (Fiber E) q) ⟨x,A⟩).2 left *
            b.repr ((trivializationAt AdjointModel (Fiber E) q) ⟨x,B⟩).2 right := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hx A B out
  let e := trivializationAt AdjointModel (Fiber E) q
  have hc := chart_actualCommutator E J q x hx A B
  change (e ⟨x,actualCommutator (E.Fiber x) A B⟩).2 =
    actualCommutator SU2Model (e ⟨x,A⟩).2 (e ⟨x,B⟩).2 at hc
  exact (congrArg (fun T : AdjointModel => b.repr T out) hc).trans
    (nativeModelCommutator_coefficient b (e ⟨x,A⟩).2 (e ⟨x,B⟩).2 out)

end KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
