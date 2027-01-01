import SC24FirstCup
import Mathlib.GroupTheory.FreeAbelianGroup

/-! Universal affine simplex bookkeeping.  A vertex `(i,j)` denotes the
pair of the original ordered vertices of a simplex.  These are auxiliary
integral formal chains; the original smooth singular carrier is unchanged.
All cancellations below are kernel checked equalities in a free abelian
group. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxHeartbeats 2000000
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Universal

abbrev Vertex := ℕ × ℕ
abbrev Cell := List Vertex
abbrev Chain := FreeAbelianGroup Cell

def simplex (s : Cell) : Chain := FreeAbelianGroup.of s

def cone (v : Vertex) : Chain →+ Chain :=
  FreeAbelianGroup.lift (fun s => simplex (v :: s))

@[simp] theorem cone_simplex (v : Vertex) (s : Cell) :
    cone v (simplex s) = simplex (v :: s) := by
  simp [cone, simplex]

def boundaryCell : Cell → Chain
  | [] => 0
  | v :: s => simplex s - cone v (boundaryCell s)

def boundary : Chain →+ Chain := FreeAbelianGroup.lift boundaryCell

@[simp] theorem boundary_simplex (s : Cell) :
    boundary (simplex s) = boundaryCell s := by
  simp [boundary, simplex]

theorem boundary_cone (v : Vertex) (c : Chain) :
    boundary (cone v c) = c - cone v (boundary c) := by
  induction c using FreeAbelianGroup.induction_on with
  | zero => simp
  | of s => simp [simplex, cone, boundary, boundaryCell]
  | neg c hc => simp [hc]; abel
  | add a b ha hb => simp [ha, hb]; abel

theorem boundary_boundary_simplex (s : Cell) :
    boundary (boundary (simplex s)) = 0 := by
  induction s with
  | nil => simp [boundaryCell]
  | cons v s hs =>
    rw [boundary_simplex, boundaryCell, map_sub, boundary_cone]
    rw [← boundary_simplex s, hs]
    simp

theorem boundary_boundary (c : Chain) : boundary (boundary c) = 0 := by
  induction c using FreeAbelianGroup.induction_on with
  | zero => simp
  | of s => exact boundary_boundary_simplex s
  | neg c hc => simp [hc]
  | add a b ha hb => simp [ha, hb]

def mapVertices (f : Vertex → Vertex) : Chain →+ Chain :=
  FreeAbelianGroup.lift (fun s => simplex (s.map f))

@[simp] theorem mapVertices_simplex (f : Vertex → Vertex) (s : Cell) :
    mapVertices f (simplex s) = simplex (s.map f) := by
  simp [mapVertices, simplex]

theorem mapVertices_cone (f : Vertex → Vertex) (v : Vertex) (c : Chain) :
    mapVertices f (cone v c) = cone (f v) (mapVertices f c) := by
  induction c using FreeAbelianGroup.induction_on with
  | zero => simp
  | of s => simp [simplex, cone, mapVertices]
  | neg c hc => simp [hc]
  | add a b ha hb => simp [ha, hb]

theorem boundary_mapVertices_simplex (f : Vertex → Vertex) (s : Cell) :
    boundary (mapVertices f (simplex s)) =
      mapVertices f (boundary (simplex s)) := by
  induction s with
  | nil => simp [boundaryCell]
  | cons v s hs =>
    simp only [mapVertices_simplex, List.map_cons, boundary_simplex,
      boundaryCell, map_sub, mapVertices_cone]
    rw [← boundary_simplex, ← mapVertices_simplex, hs, boundary_simplex]

theorem boundary_mapVertices (f : Vertex → Vertex) (c : Chain) :
    boundary (mapVertices f c) = mapVertices f (boundary c) := by
  induction c using FreeAbelianGroup.induction_on with
  | zero => simp
  | of s => exact boundary_mapVertices_simplex f s
  | neg c hc => simp [hc]
  | add a b ha hb => simp [ha, hb]

def faceVertex (i : ℕ) (v : Vertex) : Vertex :=
  (if v.1 < i then v.1 else v.1+1, if v.2 < i then v.2 else v.2+1)

def faceSum (m : ℕ) (c : Chain) : Chain :=
  ∑ i ∈ Finset.range (m+1), (-1 : ℤ)^i • mapVertices (faceVertex i) c

theorem boundary_faceSum (m : ℕ) (c : Chain) :
    boundary (faceSum m c) = faceSum m (boundary c) := by
  simp only [faceSum, map_sum, map_zsmul, boundary_mapVertices]

def diagonal (m : ℕ) : Chain :=
  simplex ((List.range (m+1)).map (fun j => (j,j)))

/- A subset of the `m` ordered steps records the horizontal steps of
the Alexander–Whitney shuffle prism; its size is the front degree. -/
def subsets : ℕ → List (List ℕ)
  | 0 => [[]]
  | m+1 => subsets m ++ (subsets m).map (fun s => s ++ [m])

def horizontalBefore (s : List ℕ) (j : ℕ) : ℕ :=
  (s.filter (fun a => a < j)).length

def shuffleCell (m : ℕ) (s : List ℕ) : Cell :=
  (List.range (m+1)).map (fun j =>
    (horizontalBefore s j, s.length+j-horizontalBefore s j))

def shuffleSign (s : List ℕ) : ℤ :=
  (-1 : ℤ)^((s.zipIdx.map (fun a => a.1-a.2)).sum)

def alexanderWhitneyDiagonal (m : ℕ) : Chain :=
  ((subsets m).map (fun s => shuffleSign s • simplex (shuffleCell m s))).sum

def defect (m : ℕ) : Chain := diagonal m - alexanderWhitneyDiagonal m

/- The cone is literal affine coning to the pair of vertex zero.  The
same recursive formula is used for every original simplex. -/
def prism : ℕ → Chain
  | 0 => 0
  | m+1 => cone (0,0) (defect (m+1) - faceSum (m+1) (prism m))

theorem prism_successor (m : ℕ) :
    prism (m+1) = cone (0,0) (defect (m+1) - faceSum (m+1) (prism m)) := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Universal
