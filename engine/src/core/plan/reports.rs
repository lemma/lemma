//! What `plan` reports of a rejected program (`engine/verification/lean/Specification/Ir/Reports.lean`): every reason of every
//! kind of premise that fails at a spot.

/// Why a program is rejected: a kind of premise (`Rejection`).
#[derive(Clone, Copy)]
pub enum Rejection {
    Scope,
    Ranking,
    Typing,
    Lengths,
    Size,
    Steps,
}

/// Where a premise is checked (`Spot`): the program, a measure, a definition, the expression of
/// a member (definition, label), or the size of a unit (definition, measure, unit).
#[derive(Clone, Copy)]
pub enum Spot {
    Program,
    Measure(usize),
    Definition(usize),
    Member(usize, usize),
    Size(usize, usize, usize),
}

/// The root expression of a definition that a path starts from (`Root`): the expression of the
/// member with this label, or the size of the unit (measure, unit name) of a table.
#[derive(Clone, Copy)]
pub enum Root {
    Member(usize),
    Size(usize, usize),
}

/// Why a premise of a rejection fails (`Reason`), constructor for constructor. A path lists the
/// indices of the parts from the root expression to the sub-expression.
pub enum Reason {
    Cycle,
    DuplicateName,
    AnnotationShape(Vec<usize>),
    UnresolvedName(Vec<usize>),
    UnknownDefinition(Vec<usize>),
    DuplicateArgument(Vec<usize>),
    ArgumentNotGiven(Vec<usize>),
    ApplicationOpen(Vec<usize>),
    Rank(Vec<usize>),
    UnitRank,
    RootOutOfRange,
    DuplicateMemberLabel,
    DuplicateTableMeasure,
    TableMeasureOutOfRange(usize),
    DuplicateUnitName(usize),
    DuplicateKeyLabel,
    KeyMemberMissing,
    KeyNotPart,
    KeyPartRange,
    FactorOutOfRange,
    FactorExponentZero,
    MeasureCycle,
    DimensionEmpty,
    DimensionTooLarge,
    OwnNotLinked,
    DeclaredTypeNotWellFormed,
    RowMemberType,
    RowFallbackNotEmpty,
    NoType(Vec<usize>),
    DeclaredTypeMismatch,
    GivenNotWhole,
    GivenLabelMismatch,
    InstanceNotBound,
    RequestMakesInstance,
    AboutMissing,
    GivenAboutOther,
    SizeNoType(Vec<usize>),
    SizeTypeMismatch,
    SizeNotPositive,
    SizeReadsGiven,
    SizeNotFactorForm,
    Length(Vec<usize>),
    Total,
    TooManyDefinitions,
    TooManyMeasures,
    TooManyOccurrences,
    TooManyBodyOccurrences,
    TooManyMembers(usize),
    TooManyRows(usize, usize),
    TooManyOperands(usize, Root, Vec<usize>),
    LengthTooLong(usize, Root, Vec<usize>),
    BoundAboveSteps,
    BoundAboveLongest,
    RoomAboveLimit,
    UnitSpanTooLarge(usize, usize),
}

/// A rejection (`Report`): where it is, the kind of premise, the cause, and whether it is
/// secondary.
pub struct Report {
    pub spot: Spot,
    pub rejection: Rejection,
    pub reason: Reason,
    pub secondary: bool,
}

/// The limits that planning takes (`Limits`): the most steps of an evaluation, and the most rows
/// and elements of other lists of a request, together.
#[derive(Clone, Copy)]
pub struct Limits {
    pub steps: usize,
    pub rows: usize,
}
