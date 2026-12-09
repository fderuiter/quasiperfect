// Zero-dependency offline Draft-07 JSON Schema validator for hermetic build checks.

function resolveRef(rootSchema, ref) {
  if (typeof ref !== 'string' || !ref.startsWith('#/')) {
    throw new Error(`Unsupported $ref "${ref}" (only local #/... references are supported)`);
  }
  const segments = ref
    .slice(2)
    .split('/')
    .map((s) => s.replace(/~1/g, '/').replace(/~0/g, '~'));
  let target = rootSchema;
  for (const seg of segments) {
    if (target === null || typeof target !== 'object' || !(seg in target)) {
      throw new Error(`Unresolvable $ref "${ref}" at segment "${seg}"`);
    }
    target = target[seg];
  }
  return target;
}

function matchesJsonType(value, expectedType) {
  if (Array.isArray(expectedType)) {
    return expectedType.some((t) => matchesJsonType(value, t));
  }
  switch (expectedType) {
    case 'null':
      return value === null;
    case 'boolean':
      return typeof value === 'boolean';
    case 'string':
      return typeof value === 'string';
    case 'number':
      return typeof value === 'number' && Number.isFinite(value);
    case 'integer':
      return typeof value === 'number' && Number.isInteger(value);
    case 'array':
      return Array.isArray(value);
    case 'object':
      return value !== null && typeof value === 'object' && !Array.isArray(value);
    default:
      return false;
  }
}

function describeType(value) {
  if (value === null) return 'null';
  if (Array.isArray(value)) return 'array';
  return typeof value;
}

function validateNode(value, rawSchema, rootSchema, pointer, errors) {
  const schema = rawSchema.$ref ? resolveRef(rootSchema, rawSchema.$ref) : rawSchema;

  if (schema.type !== undefined && !matchesJsonType(value, schema.type)) {
    errors.push(`${pointer}: expected type ${JSON.stringify(schema.type)}, got ${describeType(value)}`);
    return;
  }

  if (schema.const !== undefined && value !== schema.const) {
    errors.push(`${pointer}: expected const ${JSON.stringify(schema.const)}, got ${JSON.stringify(value)}`);
  }

  if (schema.enum !== undefined && !schema.enum.includes(value)) {
    errors.push(`${pointer}: value ${JSON.stringify(value)} is not in enum ${JSON.stringify(schema.enum)}`);
  }

  if (typeof value === 'string') {
    if (schema.minLength !== undefined && value.length < schema.minLength) {
      errors.push(`${pointer}: string length ${value.length} < minLength ${schema.minLength}`);
    }
    if (schema.pattern !== undefined && !new RegExp(schema.pattern).test(value)) {
      errors.push(
        `${pointer}: string ${JSON.stringify(value)} does not match pattern ${JSON.stringify(schema.pattern)}`,
      );
    }
  }

  if (typeof value === 'number') {
    if (schema.minimum !== undefined && value < schema.minimum) {
      errors.push(`${pointer}: value ${value} < minimum ${schema.minimum}`);
    }
  }

  if (Array.isArray(value)) {
    if (schema.minItems !== undefined && value.length < schema.minItems) {
      errors.push(`${pointer}: array length ${value.length} < minItems ${schema.minItems}`);
    }
    if (schema.items !== undefined) {
      for (let i = 0; i < value.length; i += 1) {
        validateNode(value[i], schema.items, rootSchema, `${pointer}[${i}]`, errors);
      }
    }
  }

  if (value !== null && typeof value === 'object' && !Array.isArray(value)) {
    const required = schema.required || [];
    for (const reqKey of required) {
      if (!Object.hasOwn(value, reqKey)) {
        errors.push(`${pointer}: missing required property ${JSON.stringify(reqKey)}`);
      }
    }

    const properties = schema.properties || {};
    const additionalProperties = schema.additionalProperties;

    for (const [key, propVal] of Object.entries(value)) {
      if (Object.hasOwn(properties, key)) {
        validateNode(propVal, properties[key], rootSchema, `${pointer}.${key}`, errors);
      } else if (additionalProperties === false) {
        errors.push(`${pointer}: unexpected additional property ${JSON.stringify(key)}`);
      } else if (additionalProperties && typeof additionalProperties === 'object') {
        validateNode(propVal, additionalProperties, rootSchema, `${pointer}.${key}`, errors);
      }
    }
  }
}

export function validateJsonSchema(data, schema) {
  const errors = [];
  validateNode(data, schema, schema, '$', errors);
  return errors;
}
