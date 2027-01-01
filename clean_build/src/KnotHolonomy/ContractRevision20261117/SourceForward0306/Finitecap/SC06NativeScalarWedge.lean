import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03RetainedScalarWedgeLeibniz
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativePullback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open SC01 SC03
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
local notation "Alt" => (fun k : ℕ => E [⋀^Fin k]→L[ℝ] ℂ)
local notation "R" => 𝓘(ℝ,ℝ)

def nativeComplexScalar (w : M → ℝ) (hw : ContMDiff I R ∞ w) : NativeSmooth (M:=M) I 0 := by
  let L := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearEquiv
  refine ⟨fun p => L (Complex.ofReal (w p)),?_⟩
  intro p
  let e := extChartAt I p
  have hw' : ContDiffOn ℝ ∞ (fun z => w (e.symm z)) e.target :=
    (hw.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I:=I) (n:=∞) p)).contDiffOn
  apply (L.toContinuousLinearMap.contDiff.comp_contDiffOn (Complex.ofRealCLM.contDiff.comp_contDiffOn hw')).congr
  intro z _
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

def nativeScalarWedge (k : ℕ) (a : NativeSmooth (M:=M) I 0) (b : NativeSmooth (M:=M) I k) :
    NativeSmooth (M:=M) I k := by
  refine ⟨fun p => complexWedge₀ (E := E) k (a.val p) (b.val p),?_⟩
  intro p
  exact (complexWedge₀_smooth k (nativeCoordinate I 0 a.val p) (nativeCoordinate I k b.val p)
    (extChartAt I p).target (a.property p) (b.property p)).congr
    (fun _ _ => complexWedge₀_comp (E:=E) (F:=E) _ _ _ _)

theorem nativeScalarWedge_real (w : M → ℝ) (hw : ContMDiff I R ∞ w) (k : ℕ)
    (b : NativeSmooth (M:=M) I k) (p : M) :
    (nativeScalarWedge I k (nativeComplexScalar I w hw) b).val p = w p • b.val p := by
  apply ContinuousAlternatingMap.ext
  intro v
  have h : (nativeComplexScalar I w hw).val p Fin.elim0 = Complex.ofReal (w p) := rfl
  change (nativeComplexScalar I w hw).val p Fin.elim0 * b.val p v = w p • b.val p v
  exact (congrArg (fun c : ℂ => c * b.val p v) h).trans Complex.real_smul.symm

theorem nativeScalarWedge_closed_derivative (k : ℕ) (a : NativeSmooth (M:=M) I 0)
    (b : NativeSmooth (M:=M) I k) (hb : nativeD I k b = 0) (p : M) :
    (nativeD I k (nativeScalarWedge I k a b)).val p =
      complexWedge₁ (E := E) k ((nativeD I 0 a).val p) (b.val p) := by
  let e := extChartAt I p
  let z := e p
  have hz : z ∈ e.target := e.map_source (mem_extChartAt_source p)
  let P : PointForms (M:=M) I (k+1) := fun q => complexWedge₁ (E := E) k ((nativeD I 0 a).val q) (b.val q)
  apply nativeCoordinate_center_injective I (k+1) p
    (a:=(nativeD I k (nativeScalarWedge I k a b)).val) (b:=P)
  change nativeCoordinate I (k+1) (nativeRawD I k (nativeScalarWedge I k a b).val) p z =
    nativeCoordinate I (k+1) P p z
  rw [nativeCoordinate_nativeRawD I k (nativeScalarWedge I k a b) p z hz]
  have hw : nativeCoordinate I k (nativeScalarWedge I k a b).val p =
      fun y => complexWedge₀ k (nativeCoordinate I 0 a.val p y) (nativeCoordinate I k b.val p y) :=
    funext (fun _ => complexWedge₀_comp (E:=E) (F:=E) _ _ _ _)
  rw [hw,localWedgeLeibniz₀ k _ _ _ z (a.property p) (b.property p) hz
    (uniqueDiffOn_extChartAt_target p z hz)]
  have hB : extDerivWithin (nativeCoordinate I k b.val p) e.target z = 0 := by
    refine (nativeCoordinate_nativeRawD I k b p z hz).symm.trans ?_
    change nativeCoordinate I (k+1) (nativeD I k b).val p z = 0
    rw [hb]
    rfl
  have hA := nativeCoordinate_nativeRawD I 0 a p z hz
  rw [hB,← hA]
  have hterm : complexWedge₀ (k+1) (nativeCoordinate I 0 a.val p z) 0 = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    exact mul_zero _
  rw [hterm,add_zero]
  exact (complexWedge₁_comp (E:=E) (F:=E) _ _ _ _).symm

#print axioms nativeComplexScalar
#print axioms nativeScalarWedge_real
#print axioms nativeScalarWedge_closed_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
