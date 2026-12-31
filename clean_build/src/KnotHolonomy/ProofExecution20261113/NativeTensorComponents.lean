import KnotHolonomy.ProofExecution20261113.SourceHigherJetReadout
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframeRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothSectionOperations
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothDifferential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.SmoothFirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
open KnotHolonomy.ProofExecution20261113.HigherCovariantJets
open KnotHolonomy.ProofExecution20261113.SourceHigherJetReadout
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise InnerProductSpace
run_cmd Lean.logInfo "NATIVE_TENSOR_COMPONENTS:BEGIN_NOT_PASS"
namespace KnotHolonomy.ProofExecution20261113.NativeTensorComponents

variable (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
variable {r : ℕ}
variable (T : Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) r)
variable (hT : SmoothTensor HilbertSU2 T)

def component (β : Fin r → Fin 3) : ConeSmoothSection K HilbertSU2 :=
  ⟨fun q => T q (fun j => patchedConeFrame K nu (1 : Circle) q (β j)), by
    apply contMDiffOn_univ.mp
    exact tensorEvaluation_contMDiffOn HilbertSU2 T hT Set.univ isOpen_univ
      (fun j q => patchedConeFrame K nu (1 : Circle) q (β j))
      (fun j => (patchedConeFrame_contMDiff K hnu (1 : Circle) (β j)).contMDiffOn)⟩

theorem component_full_value (β : Fin r → Fin 3) :
    ⇑(component K nu hnu T hT β) =
      fun q => T q (fun j => patchedConeFrame K nu (1 : Circle) q (β j)) := by
  rfl

def correctionCoefficient (i j l : Fin 3) : Complement K → ℝ :=
  fun q => patchedConeCoframe K nu (1 : Circle) q l
    (leviCivitaFormula (BoundaryConeMetric.metric K nu hnu)
      (fun x => patchedConeFrame K nu (1 : Circle) x j)
      (fun x => patchedConeFrame K nu (1 : Circle) x i) q)

theorem correctionCoefficient_full_value (i j l : Fin 3) :
    correctionCoefficient K nu hnu i j l =
      fun q => patchedConeCoframe K nu (1 : Circle) q l
        (leviCivitaFormula (BoundaryConeMetric.metric K nu hnu)
          (fun x => patchedConeFrame K nu (1 : Circle) x j)
          (fun x => patchedConeFrame K nu (1 : Circle) x i) q) := by
  rfl

theorem correctionCoefficient_smooth (i j l : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (correctionCoefficient K nu hnu i j l) := by
  have h := leviCivitaFormula_contMDiffOn (BoundaryConeMetric.metric K nu hnu)
    Set.univ isOpen_univ
    (fun x => patchedConeFrame K nu (1 : Circle) x i)
    (fun x => patchedConeFrame K nu (1 : Circle) x j)
    (patchedConeFrame_contMDiff K hnu (1 : Circle) i).contMDiffOn
    (patchedConeFrame_contMDiff K hnu (1 : Circle) j).contMDiffOn
  exact (patchedConeCoframe_contMDiff K hnu (1 : Circle) l).comp (contMDiffOn_univ.mp h)

run_cmd Lean.logInfo "NATIVE_TENSOR_COMPONENTS:COMPONENTS_NOT_PASS"

variable (A : TangentMatrixForm (𝓡 3) (M := Complement K))
variable (hA : ∀ p v, A p v ∈ su2)
variable (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
  (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

theorem firstTensor_component_formula (i : Fin 3) (β : Fin r → Fin 3) (q : Complement K) :
    firstTensor HilbertSU2 (BoundaryConeMetric.metric K nu hnu)
      (BoundaryOrbifoldSobolev.normConnection K A hA) T hT q
      (Fin.cons (patchedConeFrame K nu (1 : Circle) q i)
        (fun j => patchedConeFrame K nu (1 : Circle) q (β j))) =
    nativeSmoothD0 (BoundaryOrbifoldSobolev.normConnection K A hA)
      (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
      (component K nu hnu T hT β) q (patchedConeFrame K nu (1 : Circle) q i) -
    ∑ j : Fin r, ∑ l : Fin 3, correctionCoefficient K nu hnu i (β j) l q •
      component K nu hnu T hT (Function.update β j l) q := by
  classical
  let X : Fin (r + 1) → VectorField (n := 3) (M := Complement K) :=
    Fin.cons (fun x => patchedConeFrame K nu (1 : Circle) x i)
      (fun j x => patchedConeFrame K nu (1 : Circle) x (β j))
  have hX (a : Fin (r + 1)) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, X a x⟩ : TangentBundle (𝓡 3) (Complement K))) q := by
    refine Fin.cases ?_ (fun j => ?_) a
    · exact (patchedConeFrame_contMDiff K hnu (1 : Circle) i).contMDiffAt
    · exact (patchedConeFrame_contMDiff K hnu (1 : Circle) (β j)).contMDiffAt
  have hs := covariantStep_eq_firstTensor HilbertSU2 (BoundaryConeMetric.metric K nu hnu)
    (BoundaryOrbifoldSobolev.normConnection K A hA) T hT q X hX
  have hc (j : Fin r) :
      T q (fun k => Function.update (fun t x => patchedConeFrame K nu (1 : Circle) x (β t)) j
        (leviCivitaFormula (BoundaryConeMetric.metric K nu hnu)
          (fun x => patchedConeFrame K nu (1 : Circle) x (β j))
          (fun x => patchedConeFrame K nu (1 : Circle) x i)) k q) =
      ∑ l : Fin 3, correctionCoefficient K nu hnu i (β j) l q •
        component K nu hnu T hT (Function.update β j l) q := by
    let v := fun k => patchedConeFrame K nu (1 : Circle) q (β k)
    let w := leviCivitaFormula (BoundaryConeMetric.metric K nu hnu)
      (fun x => patchedConeFrame K nu (1 : Circle) x (β j))
      (fun x => patchedConeFrame K nu (1 : Circle) x i) q
    have hu : (fun k => Function.update (fun t x => patchedConeFrame K nu (1 : Circle) x (β t)) j
        (leviCivitaFormula (BoundaryConeMetric.metric K nu hnu)
          (fun x => patchedConeFrame K nu (1 : Circle) x (β j))
          (fun x => patchedConeFrame K nu (1 : Circle) x i)) k q) =
        Function.update v j w := by
      funext k
      by_cases hk : k = j <;> simp [hk, v, w]
    rw [hu, ← patchedConeFrame_expansion K hnu (1 : Circle) q w]
    change (T q).toMultilinearMap (Function.update v j (∑ l : Fin 3,
      correctionCoefficient K nu hnu i (β j) l q • patchedConeFrame K nu (1 : Circle) q l)) = _
    rw [MultilinearMap.map_update_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [MultilinearMap.map_update_smul]
    congr 1
    apply congrArg (T q)
    funext k
    by_cases hk : k = j <;> simp [hk, v]
  have htuple : (fun a => X a q) =
      Fin.cons (patchedConeFrame K nu (1 : Circle) q i)
        (fun j => patchedConeFrame K nu (1 : Circle) q (β j)) := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a <;> rfl
  rw [htuple] at hs
  simp only [covariantStep, X, Fin.cons_zero, Fin.cons_succ] at hs
  simp_rw [hc] at hs
  simpa only [nativeSmoothD0_apply, component, ContMDiffSection.coeFn_mk] using hs.symm

run_cmd Lean.logInfo "NATIVE_TENSOR_COMPONENTS:FIRST_NOT_PASS"

variable (n : ℕ) (hn : (n : ℝ) ≠ 0)
variable (u : SmoothExtended K) (k : ℕ)

theorem scalarJet_component_succ (i : Fin 3) (β : Fin (tensorRank 0 k) → Fin 3)
    (q : Complement K) :
    scalarJetTensor K n hn A hA hreg u (k + 1) q
      (Fin.cons (patchedConeFrame K (n : ℝ) (1 : Circle) q i)
        (fun j => patchedConeFrame K (n : ℝ) (1 : Circle) q (β j))) =
    nativeSmoothD0 (BoundaryOrbifoldSobolev.normConnection K A hA)
      (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
      (component K (n : ℝ) hn (scalarJetTensor K n hn A hA hreg u k)
        (scalarJetTensor_smooth K n hn A hA hreg u k) β) q
      (patchedConeFrame K (n : ℝ) (1 : Circle) q i) -
    ∑ j : Fin (tensorRank 0 k), ∑ l : Fin 3,
      correctionCoefficient K (n : ℝ) hn i (β j) l q •
        component K (n : ℝ) hn (scalarJetTensor K n hn A hA hreg u k)
          (scalarJetTensor_smooth K n hn A hA hreg u k) (Function.update β j l) q := by
  rw [scalarJetTensor, smoothJetTensor_succ]
  exact firstTensor_component_formula K (n : ℝ) hn
    (scalarJetTensor K n hn A hA hreg u k)
    (scalarJetTensor_smooth K n hn A hA hreg u k) A hA hreg i β q

theorem oneJet_component_succ (i : Fin 3) (β : Fin (tensorRank 1 k) → Fin 3)
    (q : Complement K) :
    oneJetTensor K n hn A hA hreg u (k + 1) q
      (Fin.cons (patchedConeFrame K (n : ℝ) (1 : Circle) q i)
        (fun j => patchedConeFrame K (n : ℝ) (1 : Circle) q (β j))) =
    nativeSmoothD0 (BoundaryOrbifoldSobolev.normConnection K A hA)
      (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
      (component K (n : ℝ) hn (oneJetTensor K n hn A hA hreg u k)
        (oneJetTensor_smooth K n hn A hA hreg u k) β) q
      (patchedConeFrame K (n : ℝ) (1 : Circle) q i) -
    ∑ j : Fin (tensorRank 1 k), ∑ l : Fin 3,
      correctionCoefficient K (n : ℝ) hn i (β j) l q •
        component K (n : ℝ) hn (oneJetTensor K n hn A hA hreg u k)
          (oneJetTensor_smooth K n hn A hA hreg u k) (Function.update β j l) q := by
  rw [oneJetTensor, smoothJetTensor_succ]
  exact firstTensor_component_formula K (n : ℝ) hn
    (oneJetTensor K n hn A hA hreg u k)
    (oneJetTensor_smooth K n hn A hA hreg u k) A hA hreg i β q

run_cmd Lean.logInfo "NATIVE_TENSOR_COMPONENTS:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.NativeTensorComponents
